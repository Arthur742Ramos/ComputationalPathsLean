/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WorldPaths

/-!
# Loops at numerals are trivial

* `numeral S n`: the closed term for the number `n`.
* `loop_numeral`: **every path from a numeral to itself is connected to `refl`**, in every context.
  This needs no dependent functions, no universe and none of the optional rules.

With silent computation this is a part of the known fact that numbers form a set (Hedberg).  Here
the rules of recursion are paths, so the proof has to carry them.  It uses a function `f` of two
variables with a path from `f x a` to `x` for every `x`.  If `f a` is constant and the loop is
trivial under `f x x`, then the loop is trivial (`Loops.core`).  At zero, `f x y` is `x` for zero
`y` and `0` for a successor.  At a successor, it is the successor of the predecessor of `x` for zero
`y`, and `x` for a successor.

* `Op`: a term with one free place, given by what it does to terms.
* `Op.ap`: such a term applied to a path, with the laws that the proof needs.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ : World S R} {a b p q r s t u v w x y z : Tm S}

/-! ## Numerals -/

/-- The numeral for `n`. -/
def numeral (S : Families.{u} G) : Nat → Tm S
  | 0 => .zero
  | n + 1 => .succ (numeral S n)

theorem Derivable.numeral (hN : S.Numbers) {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) :
    ∀ n, Derivable R (tm Γ (numeral S n) .nat)
  | 0 => .zero hN hΓ
  | n + 1 => .succ hN (.numeral hN hΓ n)

@[simp] theorem numeral_subst (σ : Nat → Tm S) : ∀ n, (numeral S n).subst σ = numeral S n
  | 0 => rfl
  | n + 1 => congrArg Exp.succ (numeral_subst σ n)

namespace Loops

/-! ## Terms with a free place -/

/-- `f` is a number that depends on a number, in all contexts. -/
structure Op (R : Relations G) (f : Tm S → Tm S) : Prop where
  /-- It commutes with substitution. -/
  sub : ∀ (σ : Nat → Tm S) (a : Tm S), (f a).subst σ = f (a.subst σ)
  /-- It is typed. -/
  ok : ∀ {Δ : World S R} {a : Tm S}, Δ.Has a .nat → Δ.Has (f a) .nat

/-- `h` is a path from `f a` to `g a` for every number `a`. -/
structure Homotopy (R : Relations G) (f g h : Tm S → Tm S) : Prop where
  /-- It commutes with substitution. -/
  sub : ∀ (σ : Nat → Tm S) (a : Tm S), (h a).subst σ = h (a.subst σ)
  /-- It is typed. -/
  ok : ∀ {Δ : World S R} {a : Tm S}, Δ.Has a .nat → Δ.Has (h a) (.id .nat (f a) (g a))

/-- Apply `f` to the path `q` from `u` to `v`. -/
def ap (f : Tm S → Tm S) (u v q : Tm S) : Tm S := Tm.map .nat (f (.var 1)) u v q

variable {f g h k : Tm S → Tm S}

theorem Op.id : Op R (fun a : Tm S => a) := ⟨fun _ _ => rfl, fun h => h⟩

theorem Op.numeral (hN : S.Numbers) (n : Nat) : Op R fun _ => DependentPath.numeral S n :=
  ⟨fun σ _ => numeral_subst σ n, fun {Δ _} _ => .numeral hN Δ.ok n⟩

theorem Op.succ (hN : S.Numbers) : Op R (fun a : Tm S => .succ a) :=
  ⟨fun _ _ => rfl, fun h => .succ hN h⟩

theorem Op.comp (hf : Op R f) (hg : Op R g) : Op R fun a => f (g a) :=
  ⟨fun σ a => by rw [hf.sub, hg.sub], fun h => hf.ok (hg.ok h)⟩

theorem ap_subst (hf : Op R f) (u v q : Tm S) (σ : Nat → Tm S) :
    (ap f u v q).subst σ = ap f (u.subst σ) (v.subst σ) (q.subst σ) := by
  rw [ap, Tm.map_subst, hf.sub]; rfl

theorem ap_ok (hf : Op R f) (hq : Δ.Has q (.id .nat u v)) :
    Δ.Has (ap f u v q) (.id .nat (f u) (f v)) := by
  obtain ⟨hA, hu, hv⟩ := hq.regular.2.id_inv
  have := Derivable.map (X := .nat) Δ.ok hA hA hu hv hq (u := f (.var 1))
    (hf.ok (Δ := Δ.path hu) (Hom.end_ok hu))
  rwa [hf.sub, hf.sub] at this

theorem ap_refl (hf : Op R f) (hu : Δ.Has u .nat) :
    Connected R Δ.ctx (.id .nat (f u) (f u)) (ap f u u (.refl u)) (.refl (f u)) := by
  have := Connected.map_refl (X := .nat) Δ.ok hu.regular.2 hu.regular.2 hu (u := f (.var 1))
    (hf.ok (Δ := Δ.path hu) (Hom.end_ok hu))
  rwa [hf.sub] at this

theorem ap_congr (hf : Op R f) (e : Connected R Δ.ctx (.id .nat u v) q r) :
    Connected R Δ.ctx (.id .nat (f u) (f v)) (ap f u v q) (ap f u v r) := by
  obtain ⟨t, ht⟩ := e
  have ht : Δ.Has t _ := ht
  have hq : Δ.Has q _ := ht.regular.2.id_inv.2.1
  have h₁ : (Δ.path hq).Has q.wk.wk (.id .nat u.wk.wk v.wk.wk) := hq.wk₂ hq
  have := Connected.along ht hq (ap_ok hf h₁) (ap_ok hf (Hom.end_ok hq)) (by
    simp only [ap_subst hf, Exp.subst, hf.sub, Exp.wk_wk_inst₂, inst₂_one]
    exact .self (ap_ok hf hq))
  simpa only [ap_subst hf, Exp.subst, hf.sub, Exp.wk_wk_inst₂, inst₂_one] using this

/-- The identity does nothing to a path. -/
theorem ap_id (hq : Δ.Has q (.id .nat u v)) :
    Connected R Δ.ctx (.id .nat u v) (ap (fun a => a) u v q) q := by
  have hu := hq.regular.2.id_inv.2.1
  have hv : (Δ.path hu).Has (.var 0) (.id .nat u.wk.wk (.var 1)) := Hom.path_ok hu
  have := Connected.along hq hu (ap_ok .id hv) hv (by
    simp only [ap_subst (R := R) .id, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
    exact ap_refl .id hu)
  simpa only [ap_subst (R := R) .id, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

/-- Constants send every path to `refl`. -/
theorem ap_const (hf : Op R fun _ : Tm S => s) (hq : Δ.Has q (.id .nat u v)) :
    Connected R Δ.ctx (.id .nat s s) (ap (fun _ => s) u v q) (.refl s) := by
  have hu := hq.regular.2.id_inv.2.1
  have hv : (Δ.path hu).Has (.var 0) (.id .nat u.wk.wk (.var 1)) := Hom.path_ok hu
  have hs := hf.ok hv.regular.2.id_inv.2.1
  have e : ∀ σ, s.subst σ = s := fun σ => hf.sub σ s
  have := Connected.along hq hu (ap_ok hf hv) (.refl hs.regular.2 hs) (by
    simp only [ap_subst hf, Exp.subst, e, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
    exact ap_refl hf hu)
  simpa only [ap_subst hf, Exp.subst, e, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

/-- Composition. -/
theorem ap_comp (hf : Op R f) (hg : Op R g) (hq : Δ.Has q (.id .nat u v)) :
    Connected R Δ.ctx (.id .nat (f (g u)) (f (g v))) (ap (fun a => f (g a)) u v q)
      (ap f (g u) (g v) (ap g u v q)) := by
  have hu := hq.regular.2.id_inv.2.1
  have hv : (Δ.path hu).Has (.var 0) (.id .nat u.wk.wk (.var 1)) := Hom.path_ok hu
  have hfg : Op R fun a => f (g a) := hf.comp hg
  have := Connected.along hq hu (ap_ok hfg hv) (ap_ok hf (ap_ok hg hv)) (by
    simp only [ap_subst hfg, ap_subst hf, ap_subst hg, hf.sub, hg.sub, Exp.subst, Exp.wk_wk_inst₂,
      inst₂_one, inst₂_zero]
    exact (ap_refl hfg hu).then ((ap_congr hf (ap_refl hg hu)).then (ap_refl hf (hg.ok hu))).flip)
  simpa only [ap_subst hfg, ap_subst hf, ap_subst hg, hf.sub, hg.sub, Exp.subst, Exp.wk_wk_inst₂,
      inst₂_one, inst₂_zero] using this

/-- **Naturality.**  A homotopy from `f` to `g` gives a square over every path. -/
theorem ap_square (hf : Op R f) (hg : Op R g) (hh : Homotopy R f g h)
    (hq : Δ.Has q (.id .nat u v)) : Connected R Δ.ctx (.id .nat (f u) (g v))
      (Tm.trans .nat (f u) (f v) (g v) (ap f u v q) (h v))
      (Tm.trans .nat (f u) (g u) (g v) (h u) (ap g u v q)) := by
  have hu := hq.regular.2.id_inv.2.1
  have hv : (Δ.path hu).Has (.var 0) (.id .nat u.wk.wk (.var 1)) := Hom.path_ok hu
  have hv₁ := hv.regular.2.id_inv
  have := Connected.along hq hu ((ap_ok hf hv).trans₂ (hh.ok hv₁.2.2))
    ((hh.ok hv₁.2.1).trans₂ (ap_ok hg hv)) (by
    simp only [Tm.trans_subst, ap_subst hf, ap_subst hg, hf.sub, hg.sub, hh.sub, Exp.subst,
      Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
    exact ((Connected.trans₂ (ap_refl hf hu) (.self (hh.ok hu))).then
        (.refl_trans₂ (hh.ok hu))).then
      ((Connected.trans₂ (.self (hh.ok hu)) (ap_refl hg hu)).then (.trans_refl₂ (hh.ok hu))).flip)
  simpa only [Tm.trans_subst, ap_subst hf, ap_subst hg, hf.sub, hg.sub, hh.sub, Exp.subst,
      Exp.wk_wk_inst₂, inst₂_one, inst₂_zero] using this

/-- If a loop is trivial under `f`, then it is trivial under `g`. -/
theorem trivial_of (hf : Op R f) (hg : Op R g) (hh : Homotopy R f g h)
    (hq : Δ.Has q (.id .nat u u))
    (e : Connected R Δ.ctx (.id .nat (f u) (f u)) (ap f u u q) (.refl (f u))) :
    Connected R Δ.ctx (.id .nat (g u) (g u)) (ap g u u q) (.refl (g u)) := by
  have hu := hq.regular.2.id_inv.2.1
  have k := hh.ok hu
  have hr : Δ.Has (.refl (g u)) (.id .nat (g u) (g u)) :=
    .refl (hg.ok hu).regular.2 (hg.ok hu)
  refine .cancel_left k (ap_ok hg hq) hr ?_
  exact (ap_square hf hg hh hq).flip.then
    (((Connected.trans₂ e (.self k)).then (.refl_trans₂ k)).then (Connected.trans_refl₂ k).flip)

/-! ## The core of the argument -/

/-- `f` is a number that depends on two numbers. -/
structure Op₂ (R : Relations G) (f : Tm S → Tm S → Tm S) : Prop where
  /-- It commutes with substitution. -/
  sub : ∀ (σ : Nat → Tm S) (a b : Tm S), (f a b).subst σ = f (a.subst σ) (b.subst σ)
  /-- It is typed. -/
  ok : ∀ {Δ : World S R} {a b : Tm S}, Δ.Has a .nat → Δ.Has b .nat → Δ.Has (f a b) .nat

/-- The loop `q` at the closed number `u` is trivial if it is so under `x ↦ f x x`, all `f u x` are
the same, and `f x u` is `x`. -/
theorem core {f : Tm S → Tm S → Tm S} {h₁ h₂ : Tm S → Tm S} (hf : Op₂ R f)
    (cu : Op R fun _ : Tm S => u) (hq : Δ.Has q (.id .nat u u))
    (hd : Connected R Δ.ctx (.id .nat (f u u) (f u u)) (ap (fun x => f x x) u u q) (.refl (f u u)))
    (H₂ : Homotopy R (fun _ => f u u) (fun x => f u x) h₂)
    (H₁ : Homotopy R (fun x => f x u) (fun x => x) h₁) :
    Connected R Δ.ctx (.id .nat u u) q (.refl u) := by
  have hu := hq.regular.2.id_inv.2.1
  have eu : ∀ σ, u.subst σ = u := fun σ => cu.sub σ u
  have cu' : ∀ {Δ : World S R} {a : Tm S}, Δ.Has a .nat → Δ.Has u .nat := fun h => cu.ok h
  have o₁ : Op R fun x => f x u := ⟨fun σ a => by rw [hf.sub, eu], fun h => hf.ok h (cu' h)⟩
  have o₂ : Op R fun x => f u x := ⟨fun σ a => by rw [hf.sub, eu], fun h => hf.ok (cu' h) h⟩
  have o₀ : Op R fun _ : Tm S => f u u :=
    ⟨fun σ a => by rw [hf.sub, eu], fun h => hf.ok (cu' h) (cu' h)⟩
  have od : Op R fun x => f x x := ⟨fun σ a => hf.sub σ a a, fun h => hf.ok h h⟩
  have ew : u.wk.wk = u := by rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_eq_subst, eu]
  -- the diagonal: first the left variable, then the right one
  have diag : Connected R Δ.ctx (.id .nat (f u u) (f u u)) (ap (fun x => f x x) u u q)
      (Tm.trans .nat (f u u) (f u u) (f u u) (ap (fun x => f x u) u u q)
        (ap (fun x => f u x) u u q)) := by
    have hv : (Δ.path hu).Has (.var 0) (.id .nat u (.var 1)) := by
      have := Hom.path_ok hu; rwa [ew] at this
    have hv₁ := hv.regular.2.id_inv.2.2
    have hu' := hv.regular.2.id_inv.2.1
    -- the map `x ↦ f v x` for the variable end `v`
    have hm : (Δ.path hu).Has (Tm.map .nat (f (.var 3) (.var 1)) u (.var 1) (.var 0))
        (.id .nat (f (.var 1) u) (f (.var 1) (.var 1))) := by
      have := Derivable.map (X := .nat) (Δ.path hu).ok hu'.regular.2 hu'.regular.2 hu' hv₁ hv
        (u := f (.var 3) (.var 1)) (hf.ok (Δ := (Δ.path hu).path hu') (World.Has.wk₂ hv₁ hu')
          (Hom.end_ok hu'))
      rwa [hf.sub, hf.sub] at this
    have := Connected.along hq hu (ap_ok od hv) ((ap_ok o₁ hv).trans₂ hm) (by
      simp only [Tm.trans_subst, Tm.map_subst, ap_subst od, ap_subst o₁, hf.sub, Exp.subst, eu,
        inst₂_one, inst₂_zero]
      have := Connected.trans₂ (ap_refl o₁ hu) (ap_refl o₂ hu)
      refine (ap_refl od hu).then (Connected.flip ?_)
      have k := this.then (.refl_trans₂ (.refl (hf.ok hu hu).regular.2 (hf.ok hu hu)))
      change Connected R Δ.ctx _ (Tm.trans _ _ _ _ _ (Tm.map .nat (f u.wk.wk (.var 1)) u u _)) _
      rw [ew]; exact k)
    simp only [Tm.trans_subst, Tm.map_subst, ap_subst od, ap_subst o₁, hf.sub, Exp.subst, eu,
        inst₂_one, inst₂_zero] at this
    change Connected R Δ.ctx _ _ (Tm.trans _ _ _ _ _ (Tm.map .nat (f u.wk.wk (.var 1)) u u _))
      at this
    rwa [ew] at this
  have t₂ := trivial_of o₀ o₂ H₂ hq (ap_const o₀ hq)
  have k₁ := ap_ok o₁ hq
  have t₁ := (((Connected.trans₂ (.self k₁) t₂).then (.trans_refl₂ k₁)).flip.then diag.flip).then hd
  exact (ap_id hq).flip.then (trivial_of o₁ .id H₁ hq t₁)

/-! ## Loops at zero -/

/-- `x` for zero `y`, and `0` for a successor. -/
def left (x y : Tm S) : Tm S := .natRec .nat x .zero y

section Zero

variable (hN : S.Numbers)
include hN

theorem nat_ok (Δ : World S R) : Derivable R (ty Δ.ctx .nat) := .nat hN Δ.ok

/-- The world with one more number. -/
abbrev one (Δ : World S R) : World S R := Δ.more (nat_ok hN Δ)

/-- The step of a recursion to `nat` that is constant. -/
theorem step_ok (hx : Δ.Has x .nat) :
    Derivable R (tm (.nat :: .nat :: Δ.ctx) x.wk.wk (Ty.atSucc .nat)) :=
  ((hx.more (nat_ok hN Δ)).more (nat_ok hN (one hN Δ)))

theorem Op₂.left : Op₂ (S := S) R left :=
  ⟨fun _ _ _ => rfl, fun {Δ _ _} ha hb =>
    .natRec (C := .nat) hN (nat_ok hN (one hN Δ)) ha (step_ok hN (x := .zero) (.zero hN Δ.ok)) hb⟩

theorem left_zero (hx : Δ.Has x .nat) :
    Δ.Has (.zeroBeta .nat x .zero) (.id .nat (left x .zero) x) :=
  .zeroBeta (C := .nat) hN (nat_ok hN (one hN Δ)) hx (step_ok hN (x := .zero) (.zero hN Δ.ok))

theorem left_succ (hx : Δ.Has x .nat) (hy : Δ.Has y .nat) :
    Δ.Has (.succBeta .nat x .zero y) (.id .nat (left x (.succ y)) .zero) :=
  .succBeta (C := .nat) hN (nat_ok hN (one hN Δ)) hx (step_ok hN (x := .zero) (.zero hN Δ.ok)) hy

/-- **A homotopy by recursion.**  `z` is the path at zero, and `s k` is the path at the successor of
`k`. -/
theorem Homotopy.recN {f g s : Tm S → Tm S} {z : Tm S} (hf : Op R f) (hg : Op R g)
    (ez : ∀ σ, z.subst σ = z) (hz : ∀ Δ : World S R, Δ.Has z (.id .nat (f .zero) (g .zero)))
    (hs : Homotopy R (fun x => f (.succ x)) (fun x => g (.succ x)) s) :
    Homotopy R f g fun x => .natRec (.id .nat (f (.var 0)) (g (.var 0))) z (s (.var 1)) x := by
  refine ⟨fun σ a => ?_, fun {Δ a} ha => ?_⟩
  · simp only [Exp.subst, hf.sub, hg.sub, hs.sub, ez]; rfl
  · have hv : (one hN Δ).Has (.var 0) .nat := more_var (nat_ok hN Δ)
    have hC : Derivable R (ty (one hN Δ).ctx (.id .nat (f (.var 0)) (g (.var 0)))) :=
      .id (nat_ok hN _) (hf.ok hv) (hg.ok hv)
    have h₁ := hs.ok (Δ := (one hN Δ).more hC) (hv.more hC)
    have := Derivable.natRec (z := z) (s := s (.var 1)) hN hC (by
      simp only [Exp.subst, hf.sub, hg.sub]; exact hz Δ) (by
      simp only [Ty.atSucc, Exp.subst, hf.sub, hg.sub]; exact h₁) ha
    simp only [Exp.subst, hf.sub, hg.sub] at this
    exact this

omit hN in
theorem Homotopy.symm {f g h : Tm S → Tm S} (hf : Op R f) (hg : Op R g) (hh : Homotopy R f g h) :
    Homotopy R g f fun x => Tm.symm .nat (f x) (g x) (h x) :=
  ⟨fun σ a => by rw [Tm.symm_subst, hf.sub, hg.sub, hh.sub]; rfl, fun ha => (hh.ok ha).symm₂⟩

omit hN in
theorem Homotopy.trans {f g k h h' : Tm S → Tm S} (hf : Op R f) (hg : Op R g) (hk : Op R k)
    (hh : Homotopy R f g h) (hh' : Homotopy R g k h') :
    Homotopy R f k fun x => Tm.trans .nat (f x) (g x) (k x) (h x) (h' x) :=
  ⟨fun σ a => by rw [Tm.trans_subst, hf.sub, hg.sub, hk.sub, hh.sub, hh'.sub]; rfl,
    fun ha => (hh.ok ha).trans₂ (hh'.ok ha)⟩

omit hN in
/-- If every `f x` has a path to the closed number `c`, then all `f x` are the same. -/
theorem Homotopy.constant {f h : Tm S → Tm S} {c a : Tm S} (hf : Op R f) (hc : Op R fun _ => c)
    (ea : ∀ σ, a.subst σ = a) (ha : ∀ Δ : World S R, Δ.Has a .nat)
    (hh : Homotopy R f (fun _ => c) h) : ∃ k, Homotopy R (fun _ => f a) f k :=
  have h₀ : Op R fun _ => f a := ⟨fun σ _ => by rw [hf.sub, ea], fun {Δ _} _ => hf.ok (ha Δ)⟩
  ⟨_, .trans (h := fun _ => h a) h₀ hc hf ⟨fun σ _ => by rw [hh.sub, ea],
    fun {Δ _} _ => hh.ok (ha Δ)⟩
    (.symm hf hc hh)⟩

/-- Every loop at zero is trivial. -/
theorem loop_zero (hq : Δ.Has q (.id .nat .zero .zero)) :
    Connected R Δ.ctx (.id .nat .zero .zero) q (.refl .zero) := by
  have hl := Op₂.left (R := R) hN
  have c₀ : Op R fun _ : Tm S => .zero := .numeral hN 0
  have od : Op R fun x : Tm S => left x x := ⟨fun σ a => hl.sub σ a a, fun h => hl.ok h h⟩
  have o₂ : Op R fun x : Tm S => left .zero x :=
    ⟨fun σ a => hl.sub σ .zero a, fun {Δ _} h => hl.ok (.zero hN Δ.ok) h⟩
  have g₁ : Homotopy R (fun _ => .zero) (fun x : Tm S => left x x) _ :=
    .recN hN (z := Tm.symm .nat (left .zero .zero) .zero (.zeroBeta .nat .zero .zero))
      (s := fun k => Tm.symm .nat (left (.succ k) (.succ k)) .zero
          (.succBeta .nat (.succ k) .zero k))
      c₀ od (fun σ => Tm.symm_subst _ _ _ _ _) (fun Δ => (left_zero hN (.zero hN Δ.ok)).symm₂)
      ⟨fun σ a => Tm.symm_subst _ _ _ _ _, fun ha => (left_succ hN (.succ hN ha) ha).symm₂⟩
  have g₂ : Homotopy R (fun x : Tm S => left .zero x) (fun _ => .zero) _ :=
    .recN hN (z := .zeroBeta .nat .zero .zero) (s := fun k => .succBeta .nat .zero .zero k) o₂ c₀
      (fun _ => rfl) (fun Δ => left_zero hN (.zero hN Δ.ok))
      ⟨fun _ _ => rfl, fun {Δ _} ha => left_succ hN (.zero hN Δ.ok) ha⟩
  obtain ⟨_, H₂⟩ := Homotopy.constant (a := .zero) o₂ c₀ (fun _ => rfl) (fun Δ => .zero hN Δ.ok) g₂
  exact core hl c₀ hq (trivial_of c₀ od g₁ hq (ap_const c₀ hq)) H₂
    (h₁ := fun x => .zeroBeta .nat x .zero) ⟨fun _ _ => rfl, fun ha => left_zero hN ha⟩

end Zero

/-! ## Loops at a successor -/

/-- The predecessor. -/
abbrev pr (x : Tm S) : Tm S := .natRec .nat .zero (.var 1) x

/-- The successor of the predecessor of `x` for zero `y`, and `x` for a successor. -/
def back (x y : Tm S) : Tm S := .natRec .nat (.succ (pr x)) x.wk.wk y

section Succ

variable (hN : S.Numbers)
include hN

private theorem prStep_ok : Derivable R (tm (.nat :: .nat :: Δ.ctx) (.var 1) (Ty.atSucc .nat)) :=
  (more_var (nat_ok hN Δ)).more (nat_ok hN (one hN Δ))

theorem Op.pr : Op (S := S) R pr :=
  ⟨fun _ _ => rfl, fun {Δ _} ha => .natRec (C := .nat) hN (nat_ok hN (one hN Δ)) (.zero hN Δ.ok)
    (prStep_ok hN) ha⟩

theorem pr_succ (hx : Δ.Has x .nat) :
    Δ.Has (.succBeta .nat .zero (.var 1) x) (.id .nat (pr (.succ x)) x) :=
  .succBeta (C := .nat) hN (nat_ok hN (one hN Δ)) (.zero hN Δ.ok) (prStep_ok hN) hx

theorem Op₂.back : Op₂ (S := S) R back := by
  refine ⟨fun σ a b => ?_, fun {Δ _ _} ha hb =>
    .natRec (C := .nat) hN (nat_ok hN (one hN Δ)) (.succ hN ((Op.pr hN).ok ha)) (step_ok hN ha) hb⟩
  simp only [Loops.back, Exp.subst, wk_subst_lift]; rfl

theorem back_zero (hx : Δ.Has x .nat) : Δ.Has (.zeroBeta .nat (.succ (pr x)) x.wk.wk)
    (.id .nat (back x .zero) (.succ (pr x))) :=
  .zeroBeta (C := .nat) hN (nat_ok hN (one hN Δ)) (.succ hN ((Op.pr hN).ok hx)) (step_ok hN hx)

theorem back_succ (hx : Δ.Has x .nat) (hy : Δ.Has y .nat) :
    Δ.Has (.succBeta .nat (.succ (pr x)) x.wk.wk y) (.id .nat (back x (.succ y)) x) := by
  have := Derivable.succBeta (C := .nat) hN (nat_ok hN (one hN Δ)) (.succ hN ((Op.pr hN).ok hx))
    (step_ok hN hx) hy
  rwa [Exp.wk_wk_inst₂] at this

omit hN in
/-- If the loops at `y` are trivial, then so are those at the start of a path to `y`. -/
theorem trivial_conj (hp : Δ.Has p (.id .nat x y))
    (H : ∀ {q : Tm S}, Δ.Has q (.id .nat y y) → Connected R Δ.ctx (.id .nat y y) q (.refl y))
    (hq : Δ.Has q (.id .nat x x)) : Connected R Δ.ctx (.id .nat x x) q (.refl x) := by
  obtain ⟨hn, hx, _⟩ := hp.regular.2.id_inv
  have hr : Δ.Has (.refl x) (.id .nat x x) := .refl hn hx
  refine .cancel_right hq hr hp (.cancel_left hp.symm₂ (hq.trans₂ hp) (hr.trans₂ hp) ?_)
  exact (H (hp.symm₂.trans₂ (hq.trans₂ hp))).then (Connected.flip
    ((Connected.trans₂ (.self hp.symm₂) (.refl_trans₂ hp)).then (.symm_trans₂ hp)))

/-- If the loops at a numeral are trivial, then so are those at its successor. -/
theorem loop_succ {n : Nat} (H : ∀ {q : Tm S}, Δ.Has q (.id .nat (numeral S n) (numeral S n)) →
      Connected R Δ.ctx (.id .nat (numeral S n) (numeral S n)) q (.refl (numeral S n)))
    (hq : Δ.Has q (.id .nat (numeral S (n + 1)) (numeral S (n + 1)))) :
    Connected R Δ.ctx (.id .nat (numeral S (n + 1)) (numeral S (n + 1))) q
      (.refl (numeral S (n + 1))) := by
  have hl := Op₂.back (R := R) hN
  have hp := Op.pr (R := R) hN
  have hs := Op.succ (R := R) hN
  have hn : ∀ Δ : World S R, Δ.Has (numeral S n) .nat := fun Δ => .numeral hN Δ.ok n
  have hm : ∀ Δ : World S R, Δ.Has (.succ (numeral S n)) .nat := fun Δ => .succ hN (hn Δ)
  have c₁ : Op R fun _ : Tm S => .succ (numeral S n) := .numeral hN (n + 1)
  have hsp : Op R fun x : Tm S => .succ (pr x) := hs.comp hp
  have od : Op R fun x : Tm S => back x x := ⟨fun σ a => hl.sub σ a a, fun h => hl.ok h h⟩
  have o₂ : Op R fun x : Tm S => back (.succ (numeral S n)) x :=
    ⟨fun σ a => (hl.sub σ _ a).trans (by rw [Exp.subst, numeral_subst]),
      fun {Δ _} h => hl.ok (hm Δ) h⟩
  have g₁ : Homotopy R (fun x => .succ (pr x)) (fun x : Tm S => back x x) _ :=
    .recN hN (z := Tm.symm .nat (back .zero .zero) (.succ (pr .zero))
        (.zeroBeta .nat (.succ (pr .zero)) .zero))
      (s := fun k => Tm.trans .nat (.succ (pr (.succ k))) (.succ k) (back (.succ k) (.succ k))
        (ap Exp.succ (pr (.succ k)) k (.succBeta .nat .zero (.var 1) k))
        (Tm.symm .nat (back (.succ k) (.succ k)) (.succ k)
          (.succBeta .nat (.succ (pr (.succ k))) (Exp.succ k).wk.wk k)))
      hsp od (fun σ => Tm.symm_subst _ _ _ _ _) (fun Δ => (back_zero hN (.zero hN Δ.ok)).symm₂)
      ⟨fun σ a => by
        simp only [Tm.trans_subst, Tm.symm_subst, ap_subst hs, Exp.subst, hl.sub, wk_subst_lift]
        rfl, fun ha => (ap_ok hs (pr_succ hN ha)).trans₂ (back_succ hN (.succ hN ha) ha).symm₂⟩
  have g₂ : Homotopy R (fun x : Tm S => back (.succ (numeral S n)) x)
      (fun _ => .succ (numeral S n)) _ :=
    .recN hN (z := Tm.trans .nat (back (.succ (numeral S n)) .zero)
        (.succ (pr (.succ (numeral S n)))) (.succ (numeral S n))
        (.zeroBeta .nat (.succ (pr (.succ (numeral S n)))) (Exp.succ (numeral S n)).wk.wk)
        (ap Exp.succ (pr (.succ (numeral S n))) (numeral S n)
          (.succBeta .nat .zero (.var 1) (numeral S n))))
      (s := fun k => .succBeta .nat (.succ (pr (.succ (numeral S n))))
        (Exp.succ (numeral S n)).wk.wk k) o₂ c₁
      (fun σ => by
        simp only [Tm.trans_subst, ap_subst hs, Exp.subst, hl.sub, wk_subst_lift, numeral_subst]
        rfl) (fun Δ => (back_zero hN (hm Δ)).trans₂ (ap_ok hs (pr_succ hN (hn Δ))))
      ⟨fun σ a => by simp only [Exp.subst, wk_subst_lift, numeral_subst]; rfl,
        fun {Δ _} ha => back_succ hN (hm Δ) ha⟩
  obtain ⟨_, H₂⟩ := Homotopy.constant (a := .succ (numeral S n)) o₂ c₁
    (fun σ => numeral_subst σ (n + 1)) hm g₂
  have t := (ap_comp hs hp hq).then ((ap_congr hs (trivial_conj (pr_succ hN (hn Δ)) H
    (ap_ok hp hq))).then (ap_refl hs (hp.ok (hm Δ))))
  exact core hl c₁ hq (trivial_of hsp od g₁ hq t) H₂
    (h₁ := fun x => .succBeta .nat (.succ (pr x)) x.wk.wk (numeral S n))
    ⟨fun σ a => by simp only [Exp.subst, wk_subst_lift, numeral_subst]; rfl,
      fun {Δ _} ha => back_succ hN ha (hn Δ)⟩

end Succ

end Loops

open Loops in
/-- **Every path from a numeral to itself is trivial**, in every context. -/
theorem loop_numeral (hN : S.Numbers) : ∀ (n : Nat) {q : Tm S},
    Δ.Has q (.id .nat (numeral S n) (numeral S n)) →
    Connected R Δ.ctx (.id .nat (numeral S n) (numeral S n)) q (.refl (numeral S n))
  | 0, _, hq => loop_zero hN hq
  | n + 1, _, hq => loop_succ hN (loop_numeral hN n) hq

/-- Two paths from a numeral to the same number are connected. -/
theorem connected_of_numeral (hN : S.Numbers) {n : Nat} (hp : Δ.Has p (.id .nat (numeral S n) a))
    (hq : Δ.Has q (.id .nat (numeral S n) a)) :
    Connected R Δ.ctx (.id .nat (numeral S n) a) p q := by
  have e := loop_numeral hN n (hq.trans₂ hp.symm₂)
  have h := (Connected.trans₂ e (.self hp)).then (.refl_trans₂ hp)
  exact h.flip.then ((Connected.assoc₂ hq hp.symm₂ hp).then
    ((Connected.trans₂ (.self hq) (.symm_trans₂ hp)).then (.trans_refl₂ hq)))

/-! ## Connections between two paths from a numeral -/

/-- If a type has a term `c` and, over one more variable, a path from the variable to `c`, then any
two paths between the same terms are connected. -/
theorem prop_paths {T : Ty S} {c H u v q q' : Tm S} (hT : Derivable R (ty Δ.ctx T))
    (hH : (Δ.more hT).Has H (.id T.wk (.var 0) c.wk))
    (hq : Δ.Has q (.id T u v)) (hq' : Δ.Has q' (.id T u v)) :
    Connected R Δ.ctx (.id T u v) q q' := by
  have hu : Δ.Has u T := hq.regular.2.id_inv.2.1
  have hv := hq.regular.2.id_inv.2.2
  have at' : ∀ {x : Tm S}, Δ.Has x T → Δ.Has (H.subst (inst x)) (.id T x c) := fun {x} hx => by
    have := Derivable.inst_tm Δ.ok hH hx
    simpa only [Exp.subst, Exp.wk_inst, inst_zero] using this
  -- every path is connected to `H u ⬝ (H v)⁻¹`
  have key : ∀ {r : Tm S}, Δ.Has r (.id T u v) → Connected R Δ.ctx (.id T u v) r
      (Tm.trans T u c v (H.subst (inst u)) (Tm.symm T v c (H.subst (inst v)))) := by
    intro r hr
    have hT' := hT.subStable _ _ (Δ.path hu).ok (Hom.back hu).ok
    have hw : ∀ {x : Tm S}, (Δ.path hu).Has x (T.subst (Hom.back hu).sub) →
        (Δ.path hu).Has ((H.subst (lift (Hom.back hu).sub)).subst (inst x))
          (.id (T.subst (Hom.back hu).sub) x (c.subst (Hom.back hu).sub)) := fun {x} hx => by
      have := Derivable.inst_tm (Δ.path hu).ok
        (hH.sub' (Hom.under (Hom.back hu) hT hT') rfl) hx
      simp only [Hom.under, Exp.subst, wk_subst_lift, Exp.wk_inst] at this
      exact this
    have h₁ := Hom.end_ok hu
    have h₀ := hu.sub (Hom.back hu)
    have hp := Hom.path_ok hu
    simp only [← Hom.subst_back _ hu] at h₁ hp
    have := Connected.along hr hu hp ((hw h₀).trans₂ (hw h₁).symm₂) (by
      simp only [Tm.trans_subst, Tm.symm_subst, Exp.subst, inst_subst₁, back_inst₂,
        back_inst₂_lift, inst₂_one, inst₂_zero]
      exact (Connected.trans_symm₂ (at' hu)).flip)
    simpa only [Tm.trans_subst, Tm.symm_subst, Exp.subst, inst_subst₁, back_inst₂,
        back_inst₂_lift, inst₂_one, inst₂_zero] using this
  exact (key hq).then (key hq').flip

/-- Any two connections between two paths from a numeral are connected, in every context. -/
theorem conn₂_numeral (hN : S.Numbers) {n : Nat} {b p q t t' : Tm S}
    (ht : Δ.Has t (.id (.id .nat (numeral S n) b) p q))
    (ht' : Δ.Has t' (.id (.id .nat (numeral S n) b) p q)) :
    Connected R Δ.ctx (.id (.id .nat (numeral S n) b) p q) t t' := by
  obtain ⟨hT, hp, _⟩ := ht.regular.2.id_inv
  obtain ⟨H, hH⟩ := connected_of_numeral (Δ := Δ.more hT) hN (n := n) (a := b.wk)
    (p := .var 0) (q := p.wk) (by
      have := more_var hT
      rwa [show (Exp.id .nat (numeral S n) b : Ty S).wk = .id .nat (numeral S n) b.wk by
        simp only [Exp.wk, Exp.ren, Exp.ren_eq_subst (numeral S n), numeral_subst]] at this) (by
      have := World.Has.more hp hT
      rwa [show (Exp.id .nat (numeral S n) b : Ty S).wk = .id .nat (numeral S n) b.wk by
        simp only [Exp.wk, Exp.ren, Exp.ren_eq_subst (numeral S n), numeral_subst]] at this)
  refine prop_paths hT (c := p) (H := H) ?_ ht ht'
  rwa [show (Exp.id .nat (numeral S n) b : Ty S).wk = .id .nat (numeral S n) b.wk by
        simp only [Exp.wk, Exp.ren, Exp.ren_eq_subst (numeral S n), numeral_subst]]

end ComputationalPaths.DependentPath
