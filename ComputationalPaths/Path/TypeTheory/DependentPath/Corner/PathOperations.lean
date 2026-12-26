/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Exact
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotApart

/-!
# The holonomies and areas of the path operations

* `hl_qv`: the holonomy of the value of a base path is the product of those of its edges.
* `HasDf`: the areas of a term in two interpretations differ by a given amount.  Only the
  difference is computed, because the terms of the groupoid laws have the same value in both.
* `HasDf.right`, `HasDf.left`, `HasDf.inv`: a square composed with a path on either side, and the
  inverse of a square.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open BsComp (cn)
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G}
variable {H A : Type v} [Group H] [AddCommGroup A] [DistribMulAction H A]
variable {D : Dat G H A} {num : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A}

theorem ln_ka : ln (ka (H := H) (A := A) K) = (oo H A K).sub pr := line_const (X := (BT H A K).fm) _

theorem ln_left (p : Sec (LT H A K).fm.toPre) : (ln p).sub (side false id) = oo H A K :=
  line_left (X := (BT H A K).fm) p
theorem ln_right (p : Sec (LT H A K).fm.toPre) : (ln p).sub (side true id) = oo H A K :=
  line_right (X := (BT H A K).fm) p

theorem Yt_side (α β : Sec (LT H A K).fm.toPre) (i : Bool) : (Yt α β).sub
    (side i id) = LT H A K := by
  cases i
  · exact congrArg₂ (fun a b : Sec (BT H A K).fm.toPre => (BT H A K).path a b)
      (ln_left α) (ln_left β)
  · exact congrArg₂ (fun a b : Sec (BT H A K).fm.toPre => (BT H A K).path a b)
      (ln_right α) (ln_right β)

variable {ρ : Env.{v + 1} K} {a b c : G.Vertex} {p q : Exp S .tm} {δ β α : Sec (LT H A K).fm.toPre}

/-- The value of a composite. -/
theorem ev_tr (hp : EvM (D.J num S) ρ p ⟨LT H A K, δ⟩) (hq : EvM (D.J num S) ρ q ⟨LT H A K, β⟩) :
    ∃ (l : Sec (LT H A K).fm.toPre) (y : Sec ((Yt (ka K) β).sub (side false id)).fm.toPre),
      EvM (D.J num S) ρ (Tm.trans .base (.vertex a) (.vertex b) (.vertex c) p q) ⟨LT H A K, l⟩ ∧
      Dv.mk _ y = ⟨LT H A K, δ⟩ ∧ str (Yt (ka K) β) y = ⟨LT H A K, l⟩ := by
  obtain ⟨y, hy⟩ := Dv.of_ty (x := ⟨LT H A K, δ⟩) (Yt_side (ka K) β false).symm
  obtain ⟨l, hl⟩ := Dv.of_ty (x := str (Yt (ka K) β) y) (Yt_side (ka K) β true)
  refine ⟨l, y, EvM.cast ?_ hl, hy.symm, hl⟩
  refine .J (X := BT H A K) (a' := oo H A K) (b' := oo H A K) (p' := β) hq
    (.id .base ?_ .var) (EvM.cast hp hy)
  exact EvM.cast .vertex (congrArg (Dv.mk _) ln_ka.symm)

/-- The value of an inverse. -/
theorem ev_sy (hp : EvM (D.J num S) ρ p ⟨LT H A K, α⟩) :
    ∃ (l : Sec (LT H A K).fm.toPre) (y : Sec ((Yt α (ka K)).sub (side false id)).fm.toPre),
      EvM (D.J num S) ρ (Tm.symm .base (.vertex a) (.vertex b) p) ⟨LT H A K, l⟩ ∧
      Dv.mk _ y = ⟨LT H A K, ka K⟩ ∧ str (Yt α (ka K)) y = ⟨LT H A K, l⟩ := by
  obtain ⟨y, hy⟩ := Dv.of_ty (x := ⟨LT H A K, ka K⟩) (Yt_side α (ka K) false).symm
  obtain ⟨l, hl⟩ := Dv.of_ty (x := str (Yt α (ka K)) y) (Yt_side α (ka K) true)
  refine ⟨l, y, EvM.cast ?_ hl, hy.symm, hl⟩
  refine .J (X := BT H A K) (a' := oo H A K) (b' := oo H A K) (p' := α) hp
    (.id .base .var ?_) (EvM.cast (.refl .vertex) hy)
  exact EvM.cast .vertex (congrArg (Dv.mk _) ln_ka.symm)

/-! ## Holonomies -/

theorem hl_ka : (lp (ka (H := H) (A := A) St.one)).hl = 1 := rfl

theorem hl_str {α β δ ρ : Sec (LT H A St.one).fm.toPre}
    {y : Sec ((Yt α β).sub (side false id)).fm.toPre}
    (hy : Dv.mk _ y = ⟨LT H A St.one, δ⟩) (hz : str (Yt α β) y = ⟨LT H A St.one, ρ⟩) :
    (lp α).hl * (lp ρ).hl = (lp δ).hl * (lp β).hl := by
  have h₁ : (lp α).hl = (cb α β y).g (q₂ false false) (q₂ true false) := by
    rw [← cb_left (β := β) (y := y)]; rfl
  have h₂ : (lp β).hl = (cb α β y).g (q₂ false true) (q₂ true true) := by
    rw [← cb_right (α := α) (y := y)]; rfl
  have h₃ : (lp δ).hl = (cb α β y).g (q₂ false false) (q₂ false true) := by
    rw [← cb_start hy]; rfl
  have h₄ : (lp ρ).hl = (cb α β y).g (q₂ true false) (q₂ true true) := by
    rw [← cb_end hz]; rfl
  rw [h₁, h₂, h₃, h₄, Bs.gg, Bs.gg]

/-- The holonomy of the value of a base path. -/
theorem hl_qv (hol : {a b : G.Vertex} → BasePath G a b → H) (h₀ : ∀ {a b} (e : G.Edge a b),
      hol (.edge e) = D.ho e) (h₁ : ∀ a, hol (.refl a) = 1)
    (h₂ : ∀ {a b} (p : BasePath G a b), hol p.symm = (hol p)⁻¹)
    (h₃ : ∀ {a b c} (p : BasePath G a b) (q : BasePath G b c), hol (p.trans q) = hol p * hol q)
    (p : BasePath G a b) : (lp (D.qv S p)).hl = hol p := by
  have k : ∀ {a b} (p : BasePath G a b), EvM (D.J (fun _ _ => 0) S) (ev₀ St.one) (quote S p)
    ⟨LT H A St.one, D.qv S p⟩ := fun p => D.ev_qv _ p (ev₀ St.one)
  have e : ∀ {a b} (p : BasePath G a b) {l : Sec (LT H A St.one).fm.toPre},
      EvM (D.J (fun _ _ => 0) S) (ev₀ St.one) (quote S p) ⟨LT H A St.one, l⟩ → D.qv S p = l :=
    fun p l h => Dv.inj (X := LT H A St.one) (Ev.uniq (k := .tm) (k p) h)
  induction p with
  | @edge a b x =>
    rw [h₀, e (.edge x) (.edge (e := x))]
    exact (congrArg (· * D.ho x) inv_one).trans (one_mul _)
  | refl a => rw [h₁, e (.refl a) (ev_ka a)]; rfl
  | @symm a b p ih =>
    obtain ⟨l, y, h, hy, hz⟩ := ev_sy (a := a) (b := b) (k p)
    rw [h₂, e p.symm h, ← ih]
    exact eq_inv_of_mul_eq_one_right ((hl_str hy hz).trans (one_mul _))
  | @trans a b c p q ih ih' =>
    obtain ⟨l, y, h, hy, hz⟩ := ev_tr (a := a) (b := b) (c := c) (k p) (k q)
    rw [h₃, e (p.trans q) h, ← ih, ← ih']
    exact (one_mul _).symm.trans (hl_str hy hz)

/-! ## Composites with a square -/

theorem extP_ends {ρ : Env.{v + 1} St.one} {u s₀ s₁ s : Exp S .tm}
    {e f : Sec (LT H A St.one).fm.toPre}
    {x : Sec ((LT H A St.one).path e f).fm.toPre} {l : Sec (LT H A I₁).fm.toPre}
    (hu : EvM (D.J num S) (extP ρ x) u ⟨LT H A I₁, l⟩)
    (h₀ : EvM (D.J num S) ρ s₀ ⟨LT H A St.one, e⟩)
    (h₁ : EvM (D.J num S) ρ s₁ ⟨LT H A St.one, f⟩) (hs : EvM (D.J num S) ρ s ⟨_, x⟩) :
    EvM (D.J num S) ρ (u.subst (inst₂ s₀ (.refl s₀))) ⟨LT H A St.one, l.sub (side false id)⟩ ∧
    EvM (D.J num S) ρ (u.subst (inst₂ s₁ s)) ⟨LT H A St.one, l.sub (side true id)⟩ := by
  constructor
  · have h := Ev.sub (k := .tm) hu (side false id)
    rw [extP_left] at h
    exact Ev.inst₂ (k := .tm) h₀ (.refl h₀) h
  · have h := Ev.sub (k := .tm) hu (side true id)
    rw [extP_right] at h
    exact Ev.inst₂ (k := .tm) h₁ hs h

theorem line_ends {e f : Sec (LT H A St.one).fm.toPre}
    (x x' : Sec ((LT H A St.one).path e f).fm.toPre)
    (i : Bool) : Sec.sub (line (X := (LT H A St.one).fm) x) (side i id) =
      Sec.sub (line (X := (LT H A St.one).fm) x') (side i id) :=
  (line_right_dv x i).trans (line_right_dv x' i).symm

section
variable {num' : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A} {ρ : Env.{v + 1} St.one}
variable {s t : Exp S .tm} {n m : A}

variable (D num num' ρ) in
/-- The areas of the value in two interpretations differ by `n`. -/
def HasDf (s : Exp S .tm) (e f : Sec (LT H A St.one).fm.toPre) (n : A) : Prop :=
  ∃ m m', HasAr D num ρ s e f m ∧ HasAr D num' ρ s e f m' ∧ m - m' = n

/-- A composite with a square. -/
theorem df_map {a b a' b' : G.Vertex} {p q : BasePath G a b} {p' q' : BasePath G a' b'}
    {u : Exp S .tm}
    (hs : HasDf D num num' ρ s (D.qv S p) (D.qv S q) n)
    (E : ∀ z, u.subst (inst₂ (quote S p) z) = quote S p')
    (E' : ∀ z, u.subst (inst₂ (quote S q) z) = quote S q')
    (α β δ : Sec ((LT H A St.one).path (D.qv S p) (D.qv S q)).fm.toPre → Sec (LT H A I₁).fm.toPre)
    (hα : ∀ x x' i, (α x).sub (side i id) = (α x').sub (side i id))
    (hβ : ∀ x x' i, (β x).sub (side i id) = (β x').sub (side i id))
    (hδ : ∀ x x' i, (δ x).sub (side i id) = (δ x').sub (side i id))
    (hu : ∀ (num : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A) x,
      ∃ (l : Sec (LT H A I₁).fm.toPre) (y : Sec ((Yt (α x) (β x)).sub (side false id)).fm.toPre),
        EvM (D.J num S) (extP ρ x) u ⟨LT H A I₁, l⟩ ∧ Dv.mk _ y = ⟨LT H A I₁, δ x⟩ ∧
        str (Yt (α x) (β x)) y = ⟨LT H A I₁, l⟩) :
    ∃ x x' k, HasDf D num num' ρ (Tm.map (Coef.pathTy S a' b') u (quote S p) (quote S q) s)
        (D.qv S p') (D.qv S q') k ∧ (lp (line (X := (LT H A St.one).fm) x)).ar -
          (lp (line (X := (LT H A St.one).fm) x')).ar = n ∧
      (lp (α x)).hol • k = (lp (δ x)).ar - (lp (δ x')).ar +
        (lp (δ x)).hol • ((lp (β x)).ar - (lp (β x')).ar) - ((lp (α x)).ar - (lp (α x')).ar) := by
  obtain ⟨m, m', ⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩, rfl⟩ := hs
  have key : ∀ {num : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A}
      {x : Sec ((LT H A St.one).path (D.qv S p) (D.qv S q)).fm.toPre}
          (hx : EvM (D.J num S) ρ s ⟨_, x⟩),
      ∃ (l : Sec (LT H A I₁).fm.toPre) (y : Sec ((Yt (α x) (β x)).sub (side false id)).fm.toPre),
      Dv.mk _ y = ⟨LT H A I₁, δ x⟩ ∧ str (Yt (α x) (β x)) y = ⟨LT H A I₁, l⟩ ∧
      HasAr D num ρ (Tm.map (Coef.pathTy S a' b') u (quote S p) (quote S q) s)
        (D.qv S p') (D.qv S q') (lp l).ar := by
    intro num x hx
    obtain ⟨l, y, hl, hy, hz⟩ := hu num x
    obtain ⟨e₀, e₁⟩ := extP_ends hl (D.ev_qv num p ρ) (D.ev_qv num q ρ) hx
    rw [E] at e₀; rw [E'] at e₁
    exact ⟨l, y, hy, hz, .map (D.ev_qv num p ρ) hx hl
      (Dv.inj (X := LT H A St.one) (Ev.uniq (k := .tm) e₀ (D.ev_qv num _ ρ)))
      (Dv.inj (X := LT H A St.one) (Ev.uniq (k := .tm) e₁ (D.ev_qv num _ ρ)))⟩
  obtain ⟨l, y, hy, hz, H₁⟩ := key hx
  obtain ⟨l', y', hy', hz', H₂⟩ := key hx'
  exact ⟨x, x', _, ⟨_, _, H₁, H₂, rfl⟩, by rw [sq_eq, sq_eq],
    ar_comp hy hy' hz hz' (hα x x') (hβ x x') (hδ x x')⟩

theorem HasDf.right {a b c : G.Vertex} {p q : BasePath G a b}
    (h : HasDf D num num' ρ s (D.qv S p) (D.qv S q) n) (r : BasePath G b c) :
    HasDf D num num' ρ (Tm.map (Coef.pathTy S a c)
      (.trans .base (.vertex a) (.vertex b) (.vertex c) (.var 1) (quote S r)) (quote S p)
          (quote S q) s)
      (D.qv S (p.trans r)) (D.qv S (q.trans r)) n := by
  have E : ∀ (p : BasePath G a b) z, (Tm.trans .base (.vertex a) (.vertex b) (.vertex c) (.var 1)
      (quote S r)).subst (inst₂ (quote S p) z) = quote S (p.trans r) := fun p z => by
    simp [Tm.trans_subst, quote_subst, quote, Exp.subst, inst₂]
  obtain ⟨x, x', k, H₁, rfl, e⟩ := df_map h (E p) (E q) (fun _ => ka I₁)
    (fun _ => (D.qv S r).sub (Interp.bang I₁)) (fun x => line (X := (LT H A St.one).fm) x)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) line_ends fun num x =>
    ev_tr (.var (i := 1)) (D.ev_qv num r _)
  rw [show (lp (ka I₁)).hol = (1 : H) from rfl, one_smul, sub_self, smul_zero, sub_self, add_zero,
    sub_zero] at e
  rwa [← e]

theorem HasDf.left {a b c : G.Vertex} {p q : BasePath G b c}
    (h : HasDf D num num' ρ s (D.qv S p) (D.qv S q) n) (r : BasePath G a b) :
    HasDf D num num' ρ (Tm.map (Coef.pathTy S a c)
      (.trans .base (.vertex a) (.vertex b) (.vertex c) (quote S r) (.var 1)) (quote S p)
          (quote S q) s)
      (D.qv S (r.trans p)) (D.qv S (r.trans q)) ((lp (D.qv S r)).hl • n) := by
  have E : ∀ (p : BasePath G b c) z, (Tm.trans .base (.vertex a) (.vertex b) (.vertex c) (quote S r)
      (.var 1)).subst (inst₂ (quote S p) z) = quote S (r.trans p) := fun p z => by
    simp [Tm.trans_subst, quote_subst, quote, Exp.subst, inst₂]
  obtain ⟨x, x', k, H₁, rfl, e⟩ := df_map h (E p) (E q) (fun _ => ka I₁)
    (fun x => line (X := (LT H A St.one).fm) x) (fun _ => (D.qv S r).sub (Interp.bang I₁))
    (fun _ _ _ => rfl) line_ends (fun _ _ _ => rfl) fun num x => ev_tr (D.ev_qv num r _)
    (.var (i := 1))
  rw [show (lp (ka I₁)).hol = (1 : H) from rfl, one_smul, sub_self, zero_add, sub_self,
      sub_zero] at e
  have k : (lp ((D.qv S r).sub (Interp.bang I₁))).hol = (lp (D.qv S r)).hl := by rw [lp_sub]; rfl
  rw [k] at e
  rwa [← e]

theorem HasDf.inv {a b : G.Vertex} {p q : BasePath G a b}
    (h : HasDf D num num' ρ s (D.qv S p) (D.qv S q) n) :
    HasDf D num num' ρ (Tm.map (Coef.pathTy S b a) (.symm .base (.vertex a) (.vertex b) (.var 1))
      (quote S p) (quote S q) s) (D.qv S p.symm) (D.qv S q.symm) (-((lp (D.qv S p)).hl⁻¹ • n)) := by
  have E : ∀ (p : BasePath G a b) z, (Tm.symm .base (.vertex a) (.vertex b) (.var 1)).subst
      (inst₂ (quote S p) z) = quote S p.symm := fun p z => by
    simp [Tm.symm_subst, quote, Exp.subst, inst₂]
  obtain ⟨x, x', k, H₁, rfl, e⟩ := df_map h (E p) (E q) (fun x => line (X := (LT H A St.one).fm) x)
    (fun _ => ka I₁) (fun _ => ka I₁) line_ends
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun num x => ev_sy (.var (i := 1))
  have h : (lp (line (X := (LT H A St.one).fm) x)).hol = (lp (D.qv S p)).hl := by
    refine (congrArg Bs.hol (sq_eq x).symm).trans ?_
    rw [← sq_left x]; rfl
  rw [h, sub_self, smul_zero, add_zero, zero_sub] at e
  have e' := congrArg ((lp (D.qv S p)).hl⁻¹ • ·) e
  simp only [inv_smul_smul, smul_neg] at e'
  exact e' ▸ H₁

theorem HasDf.symm {a b : G.Vertex} {p q : BasePath G a b}
    (h : HasDf D num num' ρ s (D.qv S p) (D.qv S q) n) :
    HasDf D num num' ρ (Tm.symm (Coef.pathTy S a b) (quote S p) (quote S q) s) (D.qv S q) (D.qv S p)
      (-n) := by
  obtain ⟨m, m', h, h', rfl⟩ := h
  exact ⟨_, _, h.symm (D.ev_qv num p ρ), h'.symm (D.ev_qv num' p ρ), by abel⟩

theorem HasDf.trans {a b : G.Vertex} {p q r : BasePath G a b}
    (h : HasDf D num num' ρ s (D.qv S p) (D.qv S q) n)
    (k : HasDf D num num' ρ t (D.qv S q) (D.qv S r) m) :
    HasDf D num num' ρ (Tm.trans (Coef.pathTy S a b) (quote S p) (quote S q) (quote S r) s t)
      (D.qv S p) (D.qv S r) (n + m) := by
  obtain ⟨m, m', h, h', rfl⟩ := h
  obtain ⟨_, _, k, k', rfl⟩ := k
  exact ⟨_, _, h.trans (D.ev_qv num p ρ) k, h'.trans (D.ev_qv num' p ρ) k', by abel⟩

/-- Connected closed paths have the same difference. -/
theorem HasDf.eq_of_same {R : Relations G} (hI : (D.J num S).Good S R) (hI' : (D.J num' S).Good S R)
    (hT : ¬ S.TriangleAll) (hS : ¬ S.Sets) (hN : ¬ S.Numbers) {a b : G.Vertex} {p q : Exp S .tm}
    (h : Same₂ R (.vertex a) (.vertex b) p q s t) {e f e' f' : Sec (LT H A St.one).fm.toPre}
    (hs : HasDf D num num' ρ s e f n) (ht : HasDf D num num' ρ t e' f' m) : n = m := by
  obtain ⟨m, m', h₁, h₂, rfl⟩ := hs
  obtain ⟨_, _, k₁, k₂, rfl⟩ := ht
  rw [h₁.eq_of_same hI hT hS hN h k₁, h₂.eq_of_same hI' hT hS hN h k₂]

end

end ComputationalPaths.DependentPath.Corner
