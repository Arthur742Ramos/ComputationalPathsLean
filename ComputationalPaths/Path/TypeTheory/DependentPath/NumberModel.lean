/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.TermModel

/-!
# The groupoid model: natural numbers

* `SemTy.nat`: the set of natural numbers, over every environment.
* `SemTm.recAt z s k`: the result of recursion on the number `k`, by recursion on `k` outside of the
  calculus.
* `SemTm.natRec z s n`: recursion on the value of `n`.  An arrow of environments does not change
  this value, so on each arrow the term is one of the `recAt z s k` (`natRec_hom`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {M : Model S} {C : SemCtx M}

/-- The natural numbers. -/
def SemTy.nat (M : Model S) : SemTy M :=
  .discrete .nat (fun _ x => ∃ k, x = .num k) fun _ x y => x = y

theorem GoodTy.nat (hC : GoodCtx C) : GoodTy C (.nat M) := by
  refine .discrete hC ?_ (fun _ _ => rfl) ?_ ?_ ?_
  · rintro _ _ _ ⟨_, rfl⟩; rfl
  · rintro _ _ _ _ _ _ _ _ _ _ _ rfl; rfl
  · rintro _ x _ hx; exact ⟨x, hx, rfl⟩
  · rintro _ _ _ _ _ _ _ _ rfl rfl; rfl

/-- The successor. -/
def SemTm.succ (n : SemTm M) : SemTm M :=
  ⟨fun γ => .num ((n.obj γ).toNat + 1), fun g => (Pt.num ((n.obj g.tgt).toNat + 1)).one⟩

theorem GoodTm.num (hC : GoodCtx C) (k : Nat) : GoodTm C (.nat M) (.const (.num k)) :=
  .discrete (t := fun _ => .num k) hC (fun _ => ⟨k, rfl⟩) fun _ => rfl

/-- A number does not change along an arrow of environments. -/
theorem GoodTm.nat_hom {n : SemTm M} (hn : GoodTm C (.nat M) n) {g : EHom M} (hg : C.Hom g) :
    n.hom g = (SemTm.const (.num (n.obj g.src).toNat) : SemTm M).hom g := by
  obtain ⟨⟨k, hk⟩, _, e, e'⟩ := hn.hom hg
  have hk : n.obj g.src = .num k := hk
  have e : n.obj g.src = n.obj g.tgt := e
  have e' : n.arr g = (n.obj g.tgt).one := e'
  refine Arrow.ext ?_ ?_ ?_
  · change n.obj g.src = _; rw [hk]; rfl
  · change n.obj g.tgt = _; rw [← e, hk]; rfl
  · change n.arr g = _; rw [e', ← e, hk]; rfl

theorem GoodTm.succ (hC : GoodCtx C) {n : SemTm M} (hn : GoodTm C (.nat M) n) :
    GoodTm C (.nat M) n.succ :=
  .discrete (t := fun γ => .num ((n.obj γ).toNat + 1)) hC (fun _ => ⟨_, rfl⟩) fun hg =>
    congrArg (fun x : Pt M => Pt.num (x.toNat + 1)) (hn.hom hg).2.2.1

/-- The result of recursion on the number `k`. -/
def SemTm.recAt (z s : SemTm M) : Nat → SemTm M
  | 0 => z
  | k + 1 => s.pull (cons (recAt z s k) (cons (.const (.num k)) (.var M)))

/-- Recursion on the value of `n`. -/
def SemTm.natRec (z s n : SemTm M) : SemTm M :=
  ⟨fun γ => (SemTm.recAt z s (n.obj γ).toNat).obj γ,
    fun g => (SemTm.recAt z s (n.obj g.src).toNat).arr g⟩

/-- The motive at the number after a variable, in the case of a successor. -/
def SemTy.atSucc (T : SemTy M) : SemTy M :=
  T.pull (cons (.succ (.var M 1)) fun i => .var M (i + 2))

section Rec

variable {T : SemTy M} {z s n : SemTm M}

theorem SemTm.recAt_pull (σ : SemSub M) (k : Nat) :
    SemTm.recAt (z.pull σ) (s.pull σ.up.up) k = (SemTm.recAt z s k).pull σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have e : ∀ g, σ.up.up.hom (SemSub.hom (cons ((SemTm.recAt z s k).pull σ)
          (cons (.const (.num k)) (.var M))) g) =
          SemSub.hom (cons (SemTm.recAt z s k) (cons (.const (.num k)) (.var M))) (σ.hom g) := by
        intro g
        refine EHom.ext (Env.ext ?_ ?_) (Env.ext ?_ ?_) ?_ <;> funext i <;>
          rcases i with _ | _ | i <;> rfl
      simp only [recAt, ih]
      refine SemTm.ext ?_ ?_
      · funext γ; exact congrArg (fun k => s.obj k.src) (e γ.one)
      · funext g; exact congrArg s.arr (e g)

theorem SemTm.natRec_pull (σ : SemSub M) :
    SemTm.natRec (z.pull σ) (s.pull σ.up.up) (n.pull σ) = (SemTm.natRec z s n).pull σ := by
  refine SemTm.ext ?_ ?_
  · funext γ; simp only [natRec, recAt_pull]; rfl
  · funext g; simp only [natRec, recAt_pull]; rfl

theorem SemTm.succ_pull (σ : SemSub M) :
    (s.pull σ.up.up).pull (cons (.natRec (z.pull σ) (s.pull σ.up.up) (n.pull σ))
      (cons (n.pull σ) (.var M))) =
      (s.pull (cons (.natRec z s n) (cons n (.var M)))).pull σ := by
  have e : ∀ g, σ.up.up.hom (SemSub.hom (cons ((SemTm.natRec z s n).pull σ)
      (cons (n.pull σ) (.var M))) g) =
      SemSub.hom (cons (SemTm.natRec z s n) (cons n (.var M))) (σ.hom g) := by
    intro g
    refine EHom.ext (Env.ext ?_ ?_) (Env.ext ?_ ?_) ?_ <;> funext i <;>
      rcases i with _ | _ | i <;> rfl
  rw [natRec_pull]
  refine SemTm.ext ?_ ?_
  · funext γ; exact congrArg (fun k => s.obj k.src) (e γ.one)
  · funext g; exact congrArg s.arr (e g)

variable (hC : GoodCtx C) (hz : GoodTm C (T.pull (cons (.const (.num 0)) (.var M))) z)
  (hs : GoodTm ((C.ext (.nat M)).ext T) T.atSucc s)
include hC

omit hC in
/-- On an arrow of environments, recursion is recursion on one number. -/
theorem natRec_hom (hn : GoodTm C (.nat M) n) {g : EHom M} (hg : C.Hom g) :
    (SemTm.natRec z s n).hom g = (SemTm.recAt z s (n.obj g.src).toNat).hom g := by
  have e : n.obj g.src = n.obj g.tgt := (hn.hom hg).2.2.1
  refine Arrow.ext rfl ?_ rfl
  change (SemTm.recAt z s (n.obj g.tgt).toNat).obj g.tgt = _
  rw [← e]; rfl

/-- The motive at the next number, for a number and a value of the motive there. -/
theorem atSucc_pull {n r t : SemTm M}
    (h : GoodTm C (T.atSucc.pull (cons r (cons n (.var M)))) t) :
    GoodTm C (T.pull (cons n.succ (.var M))) t := by
  have e : ∀ {g}, C.Hom g → SemSub.hom (cons (.succ (.var M 1)) fun i => .var M (i + 2))
      (SemSub.hom (cons r (cons n (.var M))) g) = SemSub.hom (cons n.succ (.var M)) g := by
    intro g _
    refine EHom.ext (Env.ext ?_ ?_) (Env.ext ?_ ?_) ?_ <;> funext i <;> cases i <;> rfl
  have e' : ∀ {γ}, C.Ob γ → SemSub.ob (cons (.succ (.var M 1)) fun i => .var M (i + 2))
      (SemSub.ob (cons r (cons n (.var M))) γ) = SemSub.ob (cons n.succ (.var M)) γ := fun hγ =>
    congrArg EHom.src (e (hC.one hγ))
  refine ⟨fun hγ => ?_, fun hg => ?_, h.one, fun hg hh f => ?_⟩
  · have := h.ob hγ
    change T.Ob (SemSub.ob _ (SemSub.ob _ _)) _ at this
    rw [e' hγ] at this; exact this
  · have := h.hom hg
    change T.Hom (SemSub.hom _ (SemSub.hom _ _)) _ at this
    rw [e hg] at this; exact this
  · have := h.mul hg hh f
    change _ = T.mulAr (SemSub.hom _ (SemSub.hom _ _)) (SemSub.hom _ (SemSub.hom _ _)) _ _ at this
    rw [e hg, e hh] at this; exact this

include hz hs

theorem GoodTm.recAt : ∀ k, GoodTm C (T.pull (cons (.const (.num k)) (.var M))) (.recAt z s k)
  | 0 => hz
  | k + 1 => by
      have hk := GoodTm.recAt k
      exact atSucc_pull hC
        (hs.pull (.cons (T := T) hC (.inst hC (.num hC k)) hk))

/-- **Recursion on numbers** in the model. -/
theorem GoodTm.natRec (hn : GoodTm C (.nat M) n) :
    GoodTm C (T.pull (cons n (.var M))) (.natRec z s n) := by
  have R := fun k => GoodTm.recAt hC hz hs k
  have e : ∀ {g}, C.Hom g → SemSub.hom (cons n (.var M)) g =
      SemSub.hom (cons (.const (.num (n.obj g.src).toNat)) (.var M)) g := fun {g} hg => by
    rw [SemSub.cons_hom hC hn hg, SemSub.cons_hom hC (.num hC _) hg, hn.nat_hom hg]
  have eo : ∀ {γ}, C.Ob γ → SemSub.ob (cons n (.var M)) γ =
      SemSub.ob (cons (.const (.num (n.obj γ).toNat)) (.var M)) γ := fun hγ =>
    congrArg EHom.src (e (hC.one hγ))
  have hh := fun {g} (hg : C.Hom g) => natRec_hom (z := z) (s := s) hn hg
  refine ⟨fun {γ} hγ => ?_, fun {g} hg => ?_, fun hγ => (R _).one hγ, fun {g h} hg hh' f => ?_⟩
  · change T.Ob (SemSub.ob _ _) _
    rw [eo hγ]; exact (R _).ob hγ
  · change T.Hom (SemSub.hom _ _) _
    rw [e hg, hh hg]; exact (R _).hom hg
  · have en : n.obj h.src = n.obj g.src := by rw [← f]; exact (hn.hom hg).2.2.1.symm
    change (SemTm.recAt z s (n.obj g.src).toNat).arr _ =
      T.mulAr (SemSub.hom _ g) (SemSub.hom _ h) _ _
    rw [e hg, e hh', hh hg, hh hh', en]
    exact (R _).mul hg hh' f

/-- Recursion at a successor. -/
theorem natRec_succ (hn : GoodTm C (.nat M) n) {g : EHom M} (hg : C.Hom g) :
    (SemTm.natRec z s n.succ).hom g =
      (s.pull (cons (.natRec z s n) (cons n (.var M)))).hom g := by
  rw [natRec_hom (hn.succ hC) hg]
  have hr := GoodTm.natRec hC hz hs hn
  have hr' := GoodTm.recAt hC hz hs (n.obj g.src).toNat
  have e : SemSub.hom (cons (.natRec z s n) (cons n (.var M))) g = SemSub.hom
      (cons (.recAt z s (n.obj g.src).toNat) (cons (.const (.num (n.obj g.src).toNat))
        (.var M))) g := by
    rw [SemSub.cons_hom hC hr hg, SemSub.cons_hom hC hn hg, SemSub.cons_hom hC hr' hg,
      SemSub.cons_hom hC (.num hC _) hg, hn.nat_hom hg, natRec_hom hn hg]
  exact (congrArg s.hom e).symm

end Rec

end ComputationalPaths.DependentPath
