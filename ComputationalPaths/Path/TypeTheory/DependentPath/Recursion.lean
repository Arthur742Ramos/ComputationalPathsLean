/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.NumberValues

/-!
# The values of recursion on numbers

The value of `natRec C z s n`, if `n` has the numeral `k` as value, and the values of the two
computation paths.

* `RecursionVals`: the terms `z` and `s` with their values, the type `C` and its codes.
* `RecursionVals.step k`: the value at the numeral `k`, by recursion on `k`.  The computation path
  at `k` goes from recursion at `k` to a term whose value is known, and this value is moved back
  along it.
* `RecursionVals.val k b`: the value at `b`, if there is a path from the numeral `k` to `b`
  (`NumFam.val`).
* `RecursionVals.zeroPath`, `RecursionVals.succPath`: the values of the computation paths.  The
  first is a composite of links.  The second is one at every numeral, and `NumFam.val` gives it at
  every number.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-- The number with this value. -/
def Value.toNat : Value c → Nat
  | ⟨.num, n⟩ => n.down
  | _ => 0

theorem Value.toNat_num (n : Nat) : (num n : Value c).toNat = n := rfl

/-! ## A link before a path -/

/-- The value of the path `q` from `a` to `b`, if the link `m` between values of `a` comes before
the link `l`. -/
noncomputable def Code.before (T : Code c) (a b q : Tm S) (m l : Value c.sq) : Value c.sq :=
  T.link b ((T.res c.pr).move a b q m) l

namespace Code.Good

variable {T : Code c} (hT : T.Good) {a b q : Tm S} {m l : Value c.sq}
  (hq : c.world.Has q (.id T.ty a b)) (hm : (T.res c.pr).Rt _ (.id _) a m)
  (hl : (T.res c.pr).Rt _ (.id _) b l)
  (h : l.res (c.side false) = T.move a b q (m.res (c.side true)))
include hT hq hm hl h

theorem before_right : (Code.id T a b (m.res (c.side false)) (l.res (c.side true))).Rt c (.id c) q
    (.path (T.before a b q m l)) := by
  have hq' : c.sq.world.Has q (.id (T.res c.pr).ty a b) := by
    rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hq
  have r := (hT.res c.pr).move_right hq' hm
  have e := (hT.move_side hq hm true).trans h.symm
  refine Code.right_id.2 ⟨hq, _, rfl, hT.link_right r hl e, hT.link_end r hl e, ?_⟩
  rw [before, hT.link_start r hl e, hT.move_side hq hm false]
  refine hT.move_spec hq ?_
  have := (hT.res c.pr).res_var hm (ρ := c.side false) rfl
  rwa [Code.pr_side] at this

theorem before_res (ρ : Map c' c) : (T.res ρ).before (a.subst ρ.sub) (b.subst ρ.sub) (q.subst ρ.sub)
    (m.res ρ.sq) (l.res ρ.sq) = (T.before a b q m l).res ρ.sq := by
  have hq' : c.sq.world.Has q (.id (T.res c.pr).ty a b) := by
    rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hq
  have r := (hT.res c.pr).move_right hq' hm
  have e := (hT.move_side hq hm true).trans h.symm
  rw [before, before, ← hT.link_res r hl e ρ]
  have := (hT.res c.pr).move_res hq' hm ρ.sq
  rw [Code.res_res, Stage.pr_comp, ← Code.res_res] at this
  exact congrArg (fun m => (T.res ρ).link _ m _) this

end Code.Good

/-! ## The data of a recursion -/

/-- Recursion at `b`, under the substitution `σ`. -/
def Tm.recAt (C : Ty S) (z s : Tm S) (σ : Nat → Tm S) (b : Tm S) : Tm S :=
  .natRec (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ))) b

theorem Tm.recAt_subst (C : Ty S) (z s : Tm S) (σ τ : Nat → Tm S) (b : Tm S) :
    (Tm.recAt C z s σ b).subst τ = Tm.recAt C z s (fun i => (σ i).subst τ) (b.subst τ) := by
  simp only [Tm.recAt, Exp.subst, Exp.subst_subst, Exp.lift_subst]

/-- The terms and values that recursion on numbers uses. -/
structure RecursionVals (c : Stage S) where
  /-- The dependent type, with one more variable. -/
  mot : Ty S
  /-- The value at `zero`, as a term. -/
  zero : Tm S
  /-- The step, with two more variables. -/
  succ : Tm S
  /-- The codes of the type. -/
  fam : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'
  /-- The value of `zero`. -/
  zeroVal : Value c
  /-- The value of the step at a number and a value of the type there. -/
  succVal : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Tm S → Value c' → Value c'

namespace RecursionVals

/-- The same data, seen from a later stage. -/
noncomputable def res (R : RecursionVals c) (σ : Map c' c) : RecursionVals c' where
  mot := R.mot.subst (lift σ.sub)
  zero := R.zero.subst σ.sub
  succ := R.succ.subst (lift (lift σ.sub))
  fam c'' ρ := R.fam c'' (σ.comp ρ)
  zeroVal := R.zeroVal.res σ
  succVal c'' ρ := R.succVal c'' (σ.comp ρ)

/-- Recursion at `b`. -/
abbrev tm (R : RecursionVals c) (ρ : Map c' c) (b : Tm S) : Tm S :=
  .recAt R.mot R.zero R.succ ρ.sub b

/-- The step at the number `b` and the element `r`. -/
abbrev next (R : RecursionVals c) (ρ : Map c' c) (b r : Tm S) : Tm S :=
  R.succ.subst (cons r (cons b ρ.sub))

/-- The computation path at `zero`. -/
abbrev zeroTm (R : RecursionVals c) (ρ : Map c' c) : Tm S :=
  .zeroBeta (R.mot.subst (lift ρ.sub)) (R.zero.subst ρ.sub) (R.succ.subst (lift (lift ρ.sub)))

/-- The computation path at the number after `b`. -/
abbrev succTm (R : RecursionVals c) (ρ : Map c' c) (b : Tm S) : Tm S :=
  .succBeta (R.mot.subst (lift ρ.sub)) (R.zero.subst ρ.sub) (R.succ.subst (lift (lift ρ.sub))) b

/-- The type at `b`. -/
abbrev ty (R : RecursionVals c) (ρ : Map c' c) (b : Tm S) : Ty S := R.mot.subst (cons b ρ.sub)

/-- The parts fit together. -/
structure Good (R : RecursionVals c) : Prop where
  /-- There are numbers. -/
  num : S.Numbers
  /-- Recursion is typed. -/
  has : ∀ {c' : Stage S} {ρ : Map c' c} {b : Tm S}, c'.world.Has b .nat →
    c'.world.Has (R.tm ρ b) (R.ty ρ b)
  /-- The first computation path is typed. -/
  has_zero : ∀ {c' : Stage S} {ρ : Map c' c},
    c'.world.Has (R.zeroTm ρ) (.id (R.ty ρ .zero) (R.tm ρ .zero) (R.zero.subst ρ.sub))
  /-- The second computation path is typed. -/
  has_succ : ∀ {c' : Stage S} {ρ : Map c' c} {b : Tm S}, c'.world.Has b .nat →
    c'.world.Has (R.succTm ρ b)
      (.id (R.ty ρ (.succ b)) (R.tm ρ (.succ b)) (R.next ρ b (R.tm ρ b)))
  /-- The codes are good. -/
  good : ∀ {c' : Stage S} {ρ : Map c' c} {k : Nat} {b : Tm S}, IsNum c'.world k b →
    (R.fam c' ρ b (.num k)).Good
  /-- They are codes of the type. -/
  fam_ty : ∀ {c' : Stage S} {ρ : Map c' c} {k : Nat} {b : Tm S}, IsNum c'.world k b →
    (R.fam c' ρ b (.num k)).ty = R.ty ρ b
  /-- They commute with restriction. -/
  fam_res : ∀ {c' : Stage S} {ρ : Map c' c} {k : Nat} {b : Tm S}, IsNum c'.world k b →
    ∀ {c'' : Stage S} (τ : Map c'' c'),
      R.fam c'' (ρ.comp τ) (b.subst τ.sub) (.num k) = (R.fam c' ρ b (.num k)).res τ
  /-- The value at `zero` is right. -/
  zero_right : (R.fam c (.id c) .zero (.num 0)).Rt c (.id c) (R.zero.subst (Map.id c).sub) R.zeroVal
  /-- The values of the step are right. -/
  succ_right : ∀ {c' : Stage S} {ρ : Map c' c} {k : Nat} {b r : Tm S} {v : Value c'},
    IsNum c'.world k b → (R.fam c' ρ b (.num k)).Rt c' (.id c') r v →
      (R.fam c' ρ (.succ b) (.num (k + 1))).Rt c' (.id c') (R.next ρ b r)
        (R.succVal c' ρ b (.num k) r v)
  /-- They commute with restriction. -/
  succ_res : ∀ {c' : Stage S} {ρ : Map c' c} {k : Nat} {b r : Tm S} {v : Value c'},
    IsNum c'.world k b → (R.fam c' ρ b (.num k)).Rt c' (.id c') r v →
      ∀ {c'' : Stage S} (τ : Map c'' c'),
        R.succVal c'' (ρ.comp τ) (b.subst τ.sub) (.num k) (r.subst τ.sub) (v.res τ) =
          (R.succVal c' ρ b (.num k) r v).res τ

variable {R : RecursionVals c} {ρ : Map c' c} {b r : Tm S} {k : Nat}

/-! ### Terms in later stages -/

theorem tm_res (τ : Map c'' c') : (R.tm ρ b).subst τ.sub = R.tm (ρ.comp τ) (b.subst τ.sub) :=
  Tm.recAt_subst _ _ _ _ _ _

theorem next_res (τ : Map c'' c') : (R.next ρ b r).subst τ.sub =
    R.next (ρ.comp τ) (b.subst τ.sub) (r.subst τ.sub) := by
  rw [next, next, Exp.subst_subst]
  exact Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)

theorem zeroTm_res (τ : Map c'' c') : (R.zeroTm ρ).subst τ.sub = R.zeroTm (ρ.comp τ) := by
  simp only [zeroTm, Exp.subst, Exp.subst_subst, Exp.lift_subst]; rfl

theorem succTm_res (τ : Map c'' c') :
    (R.succTm ρ b).subst τ.sub = R.succTm (ρ.comp τ) (b.subst τ.sub) := by
  simp only [succTm, Exp.subst, Exp.subst_subst, Exp.lift_subst]; rfl

theorem res_tm {σ : Map c' c} {ρ : Map c'' c'} : (R.res σ).tm ρ b = R.tm (σ.comp ρ) b := by
  simp only [tm, res, Tm.recAt, Exp.subst_subst, Exp.lift_subst]; rfl

theorem res_next {σ : Map c' c} {ρ : Map c'' c'} :
    (R.res σ).next ρ b r = R.next (σ.comp ρ) b r := by
  change (R.succ.subst (lift (lift σ.sub))).subst _ = _
  rw [Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · rfl
  · rfl
  · exact (wk_subst_cons _ _ _).trans (wk_subst_cons _ _ _)

theorem res_ty {σ : Map c' c} {ρ : Map c'' c'} : (R.res σ).ty ρ b = R.ty (σ.comp ρ) b := by
  change (R.mot.subst (lift σ.sub)).subst _ = _
  rw [Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact wk_subst_cons _ _ _

theorem res_zeroTm {σ : Map c' c} {ρ : Map c'' c'} : (R.res σ).zeroTm ρ = R.zeroTm (σ.comp ρ) := by
  simp only [zeroTm, res, Exp.subst_subst, Exp.lift_subst]; rfl

theorem res_succTm {σ : Map c' c} {ρ : Map c'' c'} :
    (R.res σ).succTm ρ b = R.succTm (σ.comp ρ) b := by
  simp only [succTm, res, Exp.subst_subst, Exp.lift_subst]; rfl

theorem res_zero {σ : Map c' c} {ρ : Map c'' c'} :
    (R.res σ).zero.subst ρ.sub = R.zero.subst (σ.comp ρ).sub := Exp.subst_subst _ _ _

theorem res_comp (R : RecursionVals c) (σ : Map c' c) (ρ : Map c'' c') :
    (R.res σ).res ρ = R.res (σ.comp ρ) := by
  unfold res
  simp only [Exp.subst_subst, Exp.lift_subst, Value.res_res, Map.assoc]
  rfl

theorem res_id (R : RecursionVals c) : R.res (.id c) = R := by
  have e₁ : lift (Map.id c).sub = .var := lift_var
  have e₂ : lift (lift (Map.id c).sub) = .var := by rw [e₁, lift_var]
  unfold res
  rw [e₂, e₁, Map.subst_id, Exp.subst_var, Exp.subst_var, Value.res_id]; rfl

theorem tm_start (R : RecursionVals c) (b : Tm S) :
    R.tm (.id c) b = .natRec R.mot R.zero R.succ b := by
  have e₁ : lift (Map.id c).sub = .var := lift_var
  have e₂ : lift (lift (Map.id c).sub) = .var := by rw [e₁, lift_var]
  rw [tm, Tm.recAt, e₂, e₁, Map.subst_id, Exp.subst_var, Exp.subst_var]

theorem Good.res (hR : R.Good) (σ : Map c' c) : (R.res σ).Good where
  num := hR.num
  has h := by rw [res_tm, res_ty]; exact hR.has h
  has_zero {_ _} := by rw [res_zeroTm, res_tm, res_ty, res_zero]; exact hR.has_zero
  has_succ h := by rw [res_succTm, res_tm, res_tm, res_ty, res_next]; exact hR.has_succ h
  good h := hR.good h
  fam_ty h := by rw [res_ty]; exact hR.fam_ty h
  fam_res h _ τ := by
    change R.fam _ (σ.comp _) _ _ = _
    rw [← Map.assoc]; exact hR.fam_res h τ
  zero_right := by
    have h : IsNum c.world 0 .zero := .numeral hR.num 0
    have := (hR.good h).res_right hR.zero_right σ
    rw [← hR.fam_res h, Map.subst_id] at this
    rw [res_zero, Map.comp_id]
    change (R.fam c' (σ.comp (.id c')) _ _).Rt _ _ _ _
    rw [Map.comp_id]; exact this
  succ_right h h' := by rw [res_next]; exact hR.succ_right h h'
  succ_res h h' _ τ := by
    change R.succVal _ (σ.comp _) _ _ _ _ = _
    rw [← Map.assoc]; exact hR.succ_res h h' τ

/-! ### The value at a number -/

/-- The variables, without the newest one. -/
abbrev shift (i : Nat) : Tm S := .var (i + 1)

/-- Recursion as a term that depends on a number with the value `k`. -/
def recFam (R : RecursionVals c) (k : Nat) : NumFam c :=
  ⟨R.mot, .recAt R.mot R.zero R.succ shift (.var 0), fun c' ρ b => R.fam c' ρ b (.num k)⟩

theorem recFam_term : (R.recFam k).term ρ b = R.tm ρ b := Tm.recAt_subst _ _ _ _ _ _

theorem Good.recFam (hR : R.Good) (k : Nat) : (R.recFam k).Good k where
  num := hR.num
  has h := by rw [recFam_term]; exact hR.has h.has
  good h := hR.good h
  fam_ty h := hR.fam_ty h
  fam_res h _ τ := hR.fam_res h τ

theorem recFam_res (σ : Map c' c) : (R.recFam k).res σ = (R.res σ).recFam k := by
  have : (Tm.recAt R.mot R.zero R.succ shift (.var 0)).subst (lift σ.sub) =
      Tm.recAt (R.res σ).mot (R.res σ).zero (R.res σ).succ shift (.var 0) := by
    simp only [Tm.recAt, res, Exp.subst, Exp.subst_subst, Exp.lift_subst, DependentPath.lift_succ,
      Exp.wk, Exp.ren_eq_subst]
    rfl
  exact congrArg (fun t => NumFam.mk _ t _) this

/-- The value at the numeral `k` and the link of the computation path there: the value of the other
end of the computation path is moved back. -/
noncomputable def step (R : RecursionVals c) : Nat → Value c × Value c.sq
  | 0 => Value.theLink fun x l => IsBack (R.fam c (.id c) .zero (.num 0)) (R.tm (.id c) .zero)
      (R.zero.subst (Map.id c).sub) (R.zeroTm (.id c)) R.zeroVal x l
  | k + 1 => Value.theLink fun x l =>
      let n := numeral S k
      IsBack (R.fam c (.id c) (.succ n) (.num (k + 1))) (R.tm (.id c) (.succ n))
        (R.next (.id c) n (R.tm (.id c) n)) (R.succTm (.id c) n)
          (R.succVal c (.id c) n (.num k) (R.tm (.id c) n) ((R.recFam k).val k (step R k).1 n)) x l

/-- **The value of recursion at the number `b`**, if there is a path from the numeral `k` to `b`. -/
noncomputable def val (R : RecursionVals c) (k : Nat) (b : Tm S) : Value c :=
  (R.recFam k).val k (R.step k).1 b

/-- The value of the step at the number `b`. -/
noncomputable def nextVal (R : RecursionVals c) (k : Nat) (b : Tm S) : Value c :=
  R.succVal c (.id c) b (.num k) (R.tm (.id c) b) (R.val k b)

theorem num_zero (hN : S.Numbers) (Δ : World S X.rel) : IsNum Δ 0 .zero := .numeral hN 0

theorem num_succ (hN : S.Numbers) (Δ : World S X.rel) (k : Nat) :
    IsNum Δ (k + 1) (.succ (numeral S k)) := .numeral hN (k + 1)

/-- What the value and the link at the numeral `k` satisfy, for the term `b` with the value `y` at
the other end of the computation path `q`. -/
structure StepAt (R : RecursionVals c) (k : Nat) (b q : Tm S) (y : Value c) : Prop where
  /-- The computation path. -/
  path : c.world.Has q (.id (R.ty (.id c) (numeral S k)) (R.tm (.id c) (numeral S k)) b)
  /-- The value there is right. -/
  end_right : (R.fam c (.id c) (numeral S k) (.num k)).Rt c (.id c) b y
  /-- The value is moved back. -/
  back : IsBack (R.fam c (.id c) (numeral S k) (.num k)) (R.tm (.id c) (numeral S k)) b q y
    (R.step k).1 (R.step k).2

theorem theLink_back {T : Code c} (hT : T.Good) {a b q : Tm S} {y : Value c}
    (hq : c.world.Has q (.id T.ty a b)) (hy : T.Rt c (.id c) b y) :
    IsBack T a b q y (Value.theLink (IsBack T a b q y)).1 (Value.theLink (IsBack T a b q y)).2 := by
  obtain ⟨x, l, H, -⟩ := IsBack.exists hT.nice hq hy
  rw [Value.theLink_eq H fun _ _ H' => H'.unique hT.nice H]; exact H

theorem StepAt.right (hR : R.Good) {b q : Tm S} {y : Value c} (H : R.StepAt k b q y) :
    (R.recFam k).At k (R.step k).1 := by
  have hk : IsNum c.world k (numeral S k) := .numeral hR.num k
  have := (H.back.spec (hR.good hk).nice (by rw [hR.fam_ty hk]; exact H.path) H.end_right).1
  rw [NumFam.At, recFam_term]; exact this

theorem Good.step_zero (hR : R.Good) :
    R.StepAt 0 (R.zero.subst (Map.id c).sub) (R.zeroTm (.id c)) R.zeroVal where
  path := hR.has_zero
  end_right := hR.zero_right
  back := theLink_back (hR.good (num_zero hR.num _)) (by
    rw [hR.fam_ty (num_zero hR.num _)]; exact hR.has_zero) hR.zero_right

theorem val_right_of (hR : R.Good) (hx : (R.recFam k).At k (R.step k).1)
    (hb : IsNum c.world k b) :
    (R.fam c (.id c) b (.num k)).Rt c (.id c) (R.tm (.id c) b) (R.val k b) := by
  have := (R.recFam k).val_right (hR.recFam k) hx hb
  rw [recFam_term] at this; exact this

theorem Good.step_succ_of (hR : R.Good) (hx : (R.recFam k).At k (R.step k).1) :
    R.StepAt (k + 1) (R.next (.id c) (numeral S k) (R.tm (.id c) (numeral S k)))
      (R.succTm (.id c) (numeral S k)) (R.nextVal k (numeral S k)) := by
  have hk : IsNum c.world k (numeral S k) := .numeral hR.num k
  have hy := hR.succ_right hk (val_right_of hR hx hk)
  refine ⟨hR.has_succ hk.has, hy, theLink_back (hR.good (num_succ hR.num _ k)) ?_ hy⟩
  rw [hR.fam_ty (num_succ hR.num _ k)]; exact hR.has_succ hk.has

/-- The value at every numeral is right. -/
theorem Good.step_right (hR : R.Good) : ∀ k, (R.recFam k).At k (R.step k).1
  | 0 => hR.step_zero.right hR
  | k + 1 => (hR.step_succ_of (hR.step_right k)).right hR

theorem Good.step_succ (hR : R.Good) (k : Nat) :
    R.StepAt (k + 1) (R.next (.id c) (numeral S k) (R.tm (.id c) (numeral S k)))
      (R.succTm (.id c) (numeral S k)) (R.nextVal k (numeral S k)) :=
  hR.step_succ_of (hR.step_right k)

/-- **The value of recursion is right.** -/
theorem Good.val_right (hR : R.Good) (hb : IsNum c.world k b) :
    (R.fam c (.id c) b (.num k)).Rt c (.id c) (R.tm (.id c) b) (R.val k b) :=
  val_right_of hR (hR.step_right k) hb

theorem val_res_of (hR : R.Good) (hb : IsNum c.world k b) (σ : Map c' c)
    (h : ((R.res σ).step k).1 = (R.step k).1.res σ) :
    (R.res σ).val k (b.subst σ.sub) = (R.val k b).res σ := by
  rw [val, h, ← recFam_res]
  exact NumFam.val_res (hR.recFam k) (hR.step_right k) hb σ

theorem nextVal_res_of (hR : R.Good) (hb : IsNum c.world k b) (σ : Map c' c)
    (h : ((R.res σ).step k).1 = (R.step k).1.res σ) :
    (R.res σ).nextVal k (b.subst σ.sub) = (R.nextVal k b).res σ := by
  rw [nextVal, nextVal, ← hR.succ_res hb (hR.val_right hb) σ, val_res_of hR hb σ h, tm_res, res_tm]
  change R.succVal c' (σ.comp (.id c')) _ _ _ _ = R.succVal c' ((Map.id c).comp σ) _ _ _ _
  rw [Map.comp_id]; rfl

theorem fam_num (hR : R.Good) {σ : Map c' c} : (R.res σ).fam c' (.id c') (numeral S k) (.num k) =
    (R.fam c (.id c) (numeral S k) (.num k)).res σ := by
  rw [← hR.fam_res (.numeral hR.num k), numeral_subst]
  exact congrArg (fun m => R.fam c' m _ _) (Map.comp_id σ)

theorem StepAt.res (hR : R.Good) {b q b' q' : Tm S} {y : Value c} {y' : Value c'}
    (H : R.StepAt k b q y) (σ : Map c' c) (H' : (R.res σ).StepAt k b' q' y')
    (hb : b.subst σ.sub = b') (hq : q.subst σ.sub = q') (hy : y.res σ = y') :
    (R.res σ).step k = ((R.step k).1.res σ, (R.step k).2.res σ.sq) := by
  subst hb hq hy
  have hk : IsNum c.world k (numeral S k) := .numeral hR.num k
  have hk' : IsNum c'.world k (numeral S k) := .numeral hR.num k
  have h := H.back.res (hR.good hk).nice σ
  rw [← fam_num hR, show (R.tm (.id c) (numeral S k)).subst σ.sub =
    (R.res σ).tm (.id c') (numeral S k) from by
      rw [tm_res, res_tm, numeral_subst, Map.comp_id]; rfl] at h
  have h' := H'.back.unique ((hR.res σ).good hk').nice h
  exact Prod.ext h'.1 h'.2

theorem Good.step_res (hR : R.Good) (σ : Map c' c) :
    ∀ k, (R.res σ).step k = ((R.step k).1.res σ, (R.step k).2.res σ.sq)
  | 0 => hR.step_zero.res hR σ (hR.res σ).step_zero
      (by rw [res_zero, Map.comp_id]; exact Exp.subst_subst _ _ _)
      (by rw [zeroTm_res, res_zeroTm, Map.comp_id]; rfl) rfl
  | k + 1 => (hR.step_succ k).res hR σ ((hR.res σ).step_succ k)
      (by rw [next_res, res_next, tm_res, res_tm, numeral_subst, Map.comp_id]; rfl)
      (by rw [succTm_res, res_succTm, numeral_subst, Map.comp_id]; rfl) (by
      have := nextVal_res_of hR (.numeral hR.num k) σ (congrArg Prod.fst (hR.step_res σ k))
      rw [numeral_subst] at this; exact this.symm)

/-- **It commutes with restriction.** -/
theorem Good.val_res (hR : R.Good) (hb : IsNum c.world k b) (σ : Map c' c) :
    (R.res σ).val k (b.subst σ.sub) = (R.val k b).res σ :=
  val_res_of hR hb σ (congrArg Prod.fst (hR.step_res σ k))

theorem Good.nextVal_right (hR : R.Good) (hb : IsNum c.world k b) :
    (R.fam c (.id c) (.succ b) (.num (k + 1))).Rt c (.id c)
      (R.next (.id c) b (R.tm (.id c) b)) (R.nextVal k b) :=
  hR.succ_right hb (hR.val_right hb)

theorem Good.nextVal_res (hR : R.Good) (hb : IsNum c.world k b) (σ : Map c' c) :
    (R.res σ).nextVal k (b.subst σ.sub) = (R.nextVal k b).res σ :=
  nextVal_res_of hR hb σ (congrArg Prod.fst (hR.step_res σ k))

/-! ### The computation paths -/

/-- The value of the computation path at the numeral `k`, if `b` with the value `y` is the other
end: first the link from the value of recursion to the moved value, then the link of the move. -/
noncomputable def pathAt (R : RecursionVals c) (k : Nat) (b q : Tm S) : Value c.sq :=
  (R.fam c (.id c) (numeral S k) (.num k)).before (R.tm (.id c) (numeral S k)) b q
    ((R.recFam k).link k (R.step k).1) (R.step k).2

section PathAt

variable {q : Tm S} {y : Value c} (hR : R.Good) (H : R.StepAt k b q y)
include hR H

theorem StepAt.pathAt_right : (Code.id (R.fam c (.id c) (numeral S k) (.num k))
    (R.tm (.id c) (numeral S k)) b (R.val k (numeral S k)) y).Rt c (.id c) q
      (.path (R.pathAt k b q)) := by
  have hk : IsNum c.world k (numeral S k) := .numeral hR.num k
  have hT := hR.good (ρ := .id c) hk
  have hq : c.world.Has q (.id (R.fam c (.id c) (numeral S k) (.num k)).ty
    (R.tm (.id c) (numeral S k)) b) := by rw [hR.fam_ty hk]; exact H.path
  have hx := hR.step_right k
  have hF := hR.recFam k
  obtain ⟨-, h₁, h₂, h₃⟩ := H.back.spec hT.nice hq H.end_right
  have r := (R.recFam k).link_right hF hx
  rw [recFam_term] at r
  have := hT.before_right hq r h₁ (h₂.trans (by rw [(R.recFam k).link_end hF hx]))
  rwa [h₃, (R.recFam k).link_start hF hx] at this

theorem StepAt.pathAt_res {b' q' : Tm S} (σ : Map c' c) (hb : b.subst σ.sub = b')
    (hq' : q.subst σ.sub = q') : (R.res σ).pathAt k b' q' = (R.pathAt k b q).res σ.sq := by
  have hk : IsNum c.world k (numeral S k) := .numeral hR.num k
  have hT := hR.good (ρ := .id c) hk
  have hq : c.world.Has q (.id (R.fam c (.id c) (numeral S k) (.num k)).ty
    (R.tm (.id c) (numeral S k)) b) := by rw [hR.fam_ty hk]; exact H.path
  have hx := hR.step_right k
  have hF := hR.recFam k
  obtain ⟨-, h₁, h₂, h₃⟩ := H.back.spec hT.nice hq H.end_right
  have r := (R.recFam k).link_right hF hx
  rw [recFam_term] at r
  subst hb hq'
  rw [pathAt, pathAt, ← hT.before_res hq r h₁ (h₂.trans (by rw [(R.recFam k).link_end hF hx])) σ,
    hR.step_res σ k, ← recFam_res, (R.recFam k).link_res hF hx σ, fam_num hR,
    show (R.tm (.id c) (numeral S k)).subst σ.sub = (R.res σ).tm (.id c') (numeral S k) from by
      rw [tm_res, res_tm, numeral_subst, Map.comp_id]; rfl]

end PathAt

/-- The value of the computation path at `zero`. -/
noncomputable def zeroPath (R : RecursionVals c) : Value c :=
  .path (R.pathAt 0 (R.zero.subst (Map.id c).sub) (R.zeroTm (.id c)))

/-- **The value of the computation path at `zero` is right.** -/
theorem Good.zeroPath_right (hR : R.Good) : (Code.id (R.fam c (.id c) .zero (.num 0))
    (R.tm (.id c) .zero) (R.zero.subst (Map.id c).sub) (R.val 0 .zero) R.zeroVal).Rt c (.id c)
      (R.zeroTm (.id c)) R.zeroPath := hR.step_zero.pathAt_right hR

theorem Good.zeroPath_res (hR : R.Good) (σ : Map c' c) :
    (R.res σ).zeroPath = R.zeroPath.res σ :=
  congrArg Value.path (hR.step_zero.pathAt_res hR σ
    (by rw [res_zero, Map.comp_id]; exact Exp.subst_subst _ _ _)
    (by rw [zeroTm_res, res_zeroTm, Map.comp_id]; rfl))

/-- The computation path at the number after `b`, as a term that depends on a number with the value
`k`. -/
noncomputable def succFam (R : RecursionVals c) (k : Nat) : NumFam c where
  mot := .id (R.mot.subst (cons (.succ (.var 0)) shift))
    (Tm.recAt R.mot R.zero R.succ shift (.succ (.var 0)))
    (R.succ.subst (cons (Tm.recAt R.mot R.zero R.succ shift (.var 0)) (cons (.var 0) shift)))
  tm := .succBeta (R.mot.subst (lift shift)) (R.zero.subst shift) (R.succ.subst (lift (lift shift)))
    (.var 0)
  fam c' ρ b := .id (R.fam c' ρ (.succ b) (.num (k + 1))) (R.tm ρ (.succ b)) (R.next ρ b (R.tm ρ b))
    ((R.res ρ).val (k + 1) (.succ b)) ((R.res ρ).nextVal k b)

theorem succFam_term : (R.succFam k).term ρ b = R.succTm ρ b := by
  simp only [NumFam.term, succFam, succTm, Exp.subst, Exp.subst_subst, Exp.lift_subst]; rfl

theorem succFam_mot : (R.succFam k).mot.subst (cons b ρ.sub) =
    .id (R.ty ρ (.succ b)) (R.tm ρ (.succ b)) (R.next ρ b (R.tm ρ b)) := by
  have e₁ : (R.mot.subst (cons (.succ (.var 0)) shift)).subst (cons b ρ.sub) =
      R.ty ρ (.succ b) := by
    rw [Exp.subst_subst]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  have e₂ := fun b' => Tm.recAt_subst R.mot R.zero R.succ shift (cons b ρ.sub) b'
  have e₃ : (R.succ.subst (cons (Tm.recAt R.mot R.zero R.succ shift (.var 0))
      (cons (.var 0) shift))).subst (cons b ρ.sub) = R.next ρ b (R.tm ρ b) := by
    rw [Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    exacts [e₂ (.var 0), rfl, rfl]
  exact (congrArg₂ (fun A x => Exp.id A x _) e₁ (e₂ _)).trans (congrArg (Exp.id _ _) e₃)

theorem fam_id {x : Value c'} : (R.res ρ).fam c' (.id c') b x = R.fam c' ρ b x :=
  congrArg (fun m => R.fam c' m b x) (Map.comp_id ρ)

theorem tm_id : (R.res ρ).tm (.id c') b = R.tm ρ b := by rw [res_tm, Map.comp_id]

theorem next_id : (R.res ρ).next (.id c') b r = R.next ρ b r := by rw [res_next, Map.comp_id]

theorem Good.succFam (hR : R.Good) (k : Nat) : (R.succFam k).Good k where
  num := hR.num
  has h := by rw [succFam_term, succFam_mot]; exact hR.has_succ h.has
  good {c' ρ b} h := by
    have h' : IsNum c'.world (k + 1) (.succ b) := h.succ hR.num
    refine ⟨hR.good h', ?_, ?_⟩
    · have := (hR.res ρ).val_right h'
      rwa [fam_id, tm_id] at this
    · have := (hR.res ρ).nextVal_right h
      rwa [fam_id, tm_id, next_id] at this
  fam_ty h := by
    rw [succFam_mot]
    exact congrArg (fun T => Exp.id T _ _) (hR.fam_ty (h.succ hR.num))
  fam_res {c' ρ b} h c'' τ := by
    have h' : IsNum c'.world (k + 1) (.succ b) := h.succ hR.num
    have e₁ := (hR.res ρ).val_res h' τ
    have e₂ := (hR.res ρ).nextVal_res h τ
    rw [res_comp] at e₁ e₂
    have e₃ := next_res (R := R) (ρ := ρ) (b := b) (r := R.tm ρ b) τ
    rw [tm_res] at e₃
    exact Code.id_congr (hR.fam_res h' τ) (tm_res (b := .succ b) τ).symm e₃.symm e₁ e₂

theorem succFam_res (σ : Map c' c) : (R.succFam k).res σ = (R.res σ).succFam k := by
  have hs : (fun i => (shift (S := S) i).subst (lift σ.sub)) = fun i => (σ.sub i).subst shift :=
    funext fun i => Exp.ren_eq_subst _ _
  have key : ∀ b : Tm S, (Tm.recAt R.mot R.zero R.succ shift b).subst (lift σ.sub) =
      Tm.recAt (R.res σ).mot (R.res σ).zero (R.res σ).succ shift (b.subst (lift σ.sub)) :=
    fun b => by
    rw [Tm.recAt_subst, hs]
    simp only [Tm.recAt, res, Exp.subst_subst, Exp.lift_subst]
  have e₁ : (R.mot.subst (cons (.succ (.var 0)) shift)).subst (lift σ.sub) =
      (R.mot.subst (lift σ.sub)).subst (cons (.succ (.var 0)) shift) := by
    rw [Exp.subst_subst, Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · exact (congrFun hs i).trans (wk_subst_cons _ _ _).symm
  have e₂ : (R.succ.subst (cons (Tm.recAt R.mot R.zero R.succ shift (.var 0))
      (cons (.var 0) shift))).subst (lift σ.sub) = (R.succ.subst (lift (lift σ.sub))).subst
        (cons (Tm.recAt (R.res σ).mot (R.res σ).zero (R.res σ).succ shift (.var 0))
          (cons (.var 0) shift)) := by
    rw [Exp.subst_subst, Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · exact key (.var 0)
    · rfl
    · exact (congrFun hs i).trans ((wk_subst_cons _ _ _).trans (wk_subst_cons _ _ _)).symm
  have e₃ : (Exp.succBeta (R.mot.subst (lift shift)) (R.zero.subst shift)
      (R.succ.subst (lift (lift shift))) (.var 0)).subst (lift σ.sub) =
        .succBeta ((R.res σ).mot.subst (lift shift)) ((R.res σ).zero.subst shift)
          ((R.res σ).succ.subst (lift (lift shift))) (.var 0) := by
    simp only [Exp.subst, res, Exp.subst_subst, Exp.lift_subst]
    have hs' : (fun i => lift σ.sub (i + 1)) = fun i => (σ.sub i).subst shift := hs
    rw [hs']; rfl
  unfold succFam NumFam.res
  congr 1
  · exact (congrArg₂ (fun A x => Exp.id A x _) e₁ (key _)).trans (congrArg (Exp.id _ _) e₂)
  · funext c'' ρ b
    dsimp only
    rw [res_tm, res_tm, res_next, res_comp]; rfl

/-- The value of the computation path at the number after `b`. -/
noncomputable def succPath (R : RecursionVals c) (k : Nat) (b : Tm S) : Value c :=
  (R.succFam k).val k (.path (R.pathAt (k + 1)
    (R.next (.id c) (numeral S k) (R.tm (.id c) (numeral S k))) (R.succTm (.id c) (numeral S k)))) b

theorem Good.succPath_at (hR : R.Good) (k : Nat) : (R.succFam k).At k (.path (R.pathAt (k + 1)
    (R.next (.id c) (numeral S k) (R.tm (.id c) (numeral S k)))
      (R.succTm (.id c) (numeral S k)))) := by
  have := (hR.step_succ k).pathAt_right hR
  rw [NumFam.At, succFam_term]
  exact this.cast (Code.id_congr rfl rfl rfl (by rw [res_id]; rfl) (by rw [res_id]))

/-- **The value of the computation path at the number after `b` is right.** -/
theorem Good.succPath_right (hR : R.Good) (hb : IsNum c.world k b) :
    (Code.id (R.fam c (.id c) (.succ b) (.num (k + 1))) (R.tm (.id c) (.succ b))
      (R.next (.id c) b (R.tm (.id c) b)) (R.val (k + 1) (.succ b)) (R.nextVal k b)).Rt c (.id c)
        (R.succTm (.id c) b) (R.succPath k b) := by
  have := (R.succFam k).val_right (hR.succFam k) (hR.succPath_at k) hb
  rw [succFam_term] at this
  exact this.cast (Code.id_congr rfl rfl rfl (by rw [res_id]) (by rw [res_id]))

theorem Good.succPath_res (hR : R.Good) (hb : IsNum c.world k b) (σ : Map c' c) :
    (R.res σ).succPath k (b.subst σ.sub) = (R.succPath k b).res σ := by
  rw [succPath, succPath, ← (R.succFam k).val_res (hR.succFam k) (hR.succPath_at k) hb σ,
    succFam_res]
  refine congrArg (fun x => NumFam.val _ k (.path x) _) ((hR.step_succ k).pathAt_res hR σ ?_ ?_)
  · rw [next_res, res_next, tm_res, res_tm, numeral_subst, Map.comp_id]; rfl
  · rw [succTm_res, res_succTm, numeral_subst, Map.comp_id]; rfl

end RecursionVals

end ComputationalPaths.DependentPath
