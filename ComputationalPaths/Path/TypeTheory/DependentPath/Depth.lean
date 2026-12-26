/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Typing
import Mathlib.Order.MinMax

/-!
# The depth of a term

The value of `pairEta A B s` is defined by the value of the two beta steps, `Tm.obsBeta`, which is
not a part of `pairEta A B s`.  So the recursion that gives terms their values needs another
measure.  The *depth* counts how many steps `pairEta`, `triangle`, `rel`, `fnExt`,
`fnExtBeta`, `fnExtRefl`, `fnExtEta`, `fnExtTriangle` and `fnExtReflTriangle` are nested.

* `Exp.depth t ν`: the depth of `t`, if the variable `i` has the depth `ν i`.
* `Exp.depth_subst`: the depth of `t.subst σ` is the depth of `t` at the depths of `σ`.
* `Tm.depth_obsBeta_lt`, `Tm.depth_obsEta_lt`: the two computations of a pair have a smaller depth
  than the steps that mention them.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

variable {G : Graph.{u}} {S : Families.{u} G}

namespace Exp

/-- The nesting depth of the steps `pairEta`, `triangle`, `rel`, `fnExt`, `fnExtBeta`, `fnExtRefl`,
`fnExtEta`, `fnExtTriangle`, `fnExtReflTriangle`, `split` and `splitBeta`. -/
def depth : {k : Kind} → Exp S k → (Nat → Nat) → Nat
  | _, fam _ a, ν => a.depth ν
  | _, sig A B, ν => max (A.depth ν) (B.depth (cons 0 ν))
  | _, id A a b, ν => max (A.depth ν) (max (a.depth ν) (b.depth ν))
  | _, var i, ν => ν i
  | _, rel _ _, _ => 1
  | _, refl a, ν => a.depth ν
  | _, pair B a b, ν => max (B.depth (cons 0 ν)) (max (a.depth ν) (b.depth ν))
  | _, fst s, ν => s.depth ν
  | _, snd s, ν => s.depth ν
  | _, J C a d b p, ν => max (C.depth (cons 0 (cons 0 ν)))
      (max (max (a.depth ν) (d.depth ν)) (max (b.depth ν) (p.depth ν)))
  | _, fstBeta B a b, ν => max (B.depth (cons 0 ν)) (max (a.depth ν) (b.depth ν))
  | _, sndBeta B a b, ν => max (B.depth (cons 0 ν)) (max (a.depth ν) (b.depth ν))
  | _, pairEta A B s, ν => max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν)) + 1
  | _, jBeta C a d, ν => max (C.depth (cons 0 (cons 0 ν))) (max (a.depth ν) (d.depth ν))
  | _, fnExtRefl A B f, ν => max (A.depth ν) (max (B.depth (cons 0 ν)) (f.depth ν)) + 2
  | _, triangle A X B h s, ν =>
      let m := max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν))
      max (max m (X.depth ν)) (h.depth (cons m (cons m ν))) + 2
  | _, pi A B, ν => max (A.depth ν) (B.depth (cons 0 ν))
  | _, lam A B b, ν => max (A.depth ν) (max (B.depth (cons 0 ν)) (b.depth (cons 0 ν)))
  | _, app f a, ν => max (f.depth ν) (a.depth ν)
  | _, lamBeta b a, ν => max (b.depth (cons 0 ν)) (a.depth ν)
  | _, fnExt A B f f' h, ν =>
      max (max (A.depth ν) (B.depth (cons 0 ν))) (max (f.depth ν) (max (f'.depth ν) (h.depth ν))) +
        1
  | _, fnExtBeta A B f f' h a, ν =>
      max (max (max (A.depth ν) (B.depth (cons 0 ν))) (max (f.depth ν) (max (f'.depth ν)
        (h.depth ν)))) (max (a.depth ν) (B.depth (cons (a.depth ν) ν))) + 2
  | _, fnExtEta A B f f' p, ν =>
      max (max (A.depth ν) (B.depth (cons 0 ν))) (max (f.depth ν) (max (f'.depth ν) (p.depth ν))) +
        2
  | _, fnExtTriangle A B f f' p a, ν =>
      max (max (max (A.depth ν) (B.depth (cons 0 ν))) (max (f.depth ν) (max (f'.depth ν)
        (p.depth ν)))) (max (a.depth ν) (B.depth (cons (a.depth ν) ν))) + 3
  | _, fnExtReflTriangle A B f a, ν =>
      max (max (max (A.depth ν) (B.depth (cons 0 ν))) (f.depth ν))
        (max (a.depth ν) (B.depth (cons (a.depth ν) ν))) + 4
  | _, el a, ν => a.depth ν
  | _, code A, ν => A.depth ν
  | _, pack A a, ν | _, unpack A a, ν | _, unpackPack A a, ν | _, packUnpack A a, ν
  | _, codeTriangle A a, ν => max (A.depth ν) (a.depth ν)
  | _, ua a b f g h h', ν => max (max (a.depth ν) (max (b.depth ν) (f.depth ν)))
      (max (g.depth ν) (max (h.depth ν) (h'.depth ν)))
  | _, uaBeta a b f g h h' x, ν => max (max (max (a.depth ν) (max (b.depth ν) (f.depth ν)))
      (max (g.depth ν) (max (h.depth ν) (h'.depth ν)))) (x.depth ν)
  | _, succ n, ν => n.depth ν
  | _, natRec C z s n, ν | _, succBeta C z s n, ν => max (max (C.depth (cons 0 ν)) (z.depth ν))
      (max (s.depth (cons 0 (cons 0 ν))) (n.depth ν))
  | _, zeroBeta C z s, ν => max (C.depth (cons 0 ν)) (max (z.depth ν) (s.depth (cons 0 (cons 0 ν))))
  | _, split A B C c s, ν =>
      let m := max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν))
      max (max m (max (B.depth (cons m ν)) (C.depth (cons m ν)))) (c.depth (cons m (cons m ν))) + 2
  | _, splitBeta A B C c a b, ν =>
      let m := max (A.depth ν) (max (B.depth (cons 0 ν)) (max (a.depth ν) (b.depth ν)))
      max (max m (max (B.depth (cons m ν)) (C.depth (cons m ν)))) (c.depth (cons m (cons m ν))) + 3
  | _, base, _ | _, vertex _, _ | _, point _, _ | _, edge _, _ | _, over _ _ _, _ | _, univ, _
  | _, isSet _ _, _ | _, nat, _ | _, zero, _ => 0

theorem depth_mono {k : Kind} (t : Exp S k) : ∀ {ν ν' : Nat → Nat}, (∀ i, ν i ≤ ν' i) →
    t.depth ν ≤ t.depth ν' := by
  have l : ∀ {m m' : Nat} {ν ν' : Nat → Nat}, m ≤ m' → (∀ i, ν i ≤ ν' i) →
      ∀ i, cons m ν i ≤ cons m' ν' i := fun hm h i => by
    cases i with
    | zero => exact hm
    | succ i => exact h i
  induction t with
  | var i => exact fun h => h i
  | fam _ _ ih | refl _ ih | fst _ ih | snd _ ih => exact ih
  | sig A B ih ih' => exact fun h => max_le_max (ih h) (ih' (l le_rfl h))
  | id A a b ih ih₁ ih₂ => exact fun h => max_le_max (ih h) (max_le_max (ih₁ h) (ih₂ h))
  | pair _ _ _ ih ih₁ ih₂ | fstBeta _ _ _ ih ih₁ ih₂ | sndBeta _ _ _ ih ih₁ ih₂ =>
      exact fun h => max_le_max (ih (l le_rfl h)) (max_le_max (ih₁ h) (ih₂ h))
  | J _ _ _ _ _ ih i₁ i₂ i₃ i₄ =>
      exact fun h => max_le_max (ih (l le_rfl (l le_rfl h)))
        (max_le_max (max_le_max (i₁ h) (i₂ h)) (max_le_max (i₃ h) (i₄ h)))
  | jBeta _ _ _ ih i₁ i₂ =>
      exact fun h => max_le_max (ih (l le_rfl (l le_rfl h))) (max_le_max (i₁ h) (i₂ h))
  | pairEta _ _ _ ih i₁ i₂ =>
      exact fun h => Nat.succ_le_succ
        (max_le_max (ih h) (max_le_max (i₁ (l le_rfl h)) (i₂ h)))
  | fnExtRefl _ _ _ ih i₁ i₂ =>
      exact fun h => Nat.succ_le_succ (Nat.succ_le_succ
        (max_le_max (ih h) (max_le_max (i₁ (l le_rfl h)) (i₂ h))))
  | triangle _ _ _ _ _ ih i₁ i₂ i₃ i₄ =>
      intro ν ν' h
      have hm := max_le_max (ih h) (max_le_max (i₂ (l (Nat.le_refl 0) h)) (i₄ h))
      exact Nat.succ_le_succ (Nat.succ_le_succ
        (max_le_max (max_le_max hm (i₁ h)) (i₃ (l hm (l hm h)))))
  | pi A B ih ih' => exact fun h => max_le_max (ih h) (ih' (l le_rfl h))
  | lam A B b ih ih₁ ih₂ =>
      exact fun h => max_le_max (ih h) (max_le_max (ih₁ (l le_rfl h)) (ih₂ (l le_rfl h)))
  | app f a ih ih' => exact fun h => max_le_max (ih h) (ih' h)
  | lamBeta b a ih ih' => exact fun h => max_le_max (ih (l le_rfl h)) (ih' h)
  | fnExt _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ =>
      exact fun h => Nat.succ_le_succ (max_le_max (max_le_max (i₁ h) (i₂ (l le_rfl h)))
        (max_le_max (i₃ h) (max_le_max (i₄ h) (i₅ h))))
  | fnExtBeta _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
      exact fun h => Nat.succ_le_succ (Nat.succ_le_succ (max_le_max
        (max_le_max (max_le_max (i₁ h) (i₂ (l le_rfl h)))
          (max_le_max (i₃ h) (max_le_max (i₄ h) (i₅ h))))
        (max_le_max (i₆ h) (i₂ (l (i₆ h) h)))))
  | fnExtEta _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ =>
      exact fun h => Nat.succ_le_succ (Nat.succ_le_succ (max_le_max
        (max_le_max (i₁ h) (i₂ (l le_rfl h))) (max_le_max (i₃ h) (max_le_max (i₄ h) (i₅ h)))))
  | fnExtTriangle _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
      exact fun h => Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (max_le_max
        (max_le_max (max_le_max (i₁ h) (i₂ (l le_rfl h)))
          (max_le_max (i₃ h) (max_le_max (i₄ h) (i₅ h))))
        (max_le_max (i₆ h) (i₂ (l (i₆ h) h))))))
  | fnExtReflTriangle _ _ _ _ i₁ i₂ i₃ i₄ =>
      exact fun h => Nat.add_le_add_right (max_le_max
        (max_le_max (max_le_max (i₁ h) (i₂ (l le_rfl h))) (i₃ h))
        (max_le_max (i₄ h) (i₂ (l (i₄ h) h)))) 4
  | el _ ih | code _ ih => exact ih
  | pack _ _ ih ih' | unpack _ _ ih ih' | unpackPack _ _ ih ih' | packUnpack _ _ ih ih'
  | codeTriangle _ _ ih ih' => exact fun h => max_le_max (ih h) (ih' h)
  | ua _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
      exact fun h => max_le_max (max_le_max (i₁ h) (max_le_max (i₂ h) (i₃ h)))
        (max_le_max (i₄ h) (max_le_max (i₅ h) (i₆ h)))
  | uaBeta _ _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ i₇ =>
      exact fun h => max_le_max (max_le_max (max_le_max (i₁ h) (max_le_max (i₂ h) (i₃ h)))
        (max_le_max (i₄ h) (max_le_max (i₅ h) (i₆ h)))) (i₇ h)
  | succ _ ih => exact ih
  | natRec _ _ _ _ i₁ i₂ i₃ i₄ | succBeta _ _ _ _ i₁ i₂ i₃ i₄ =>
      exact fun h => max_le_max (max_le_max (i₁ (l le_rfl h)) (i₂ h))
        (max_le_max (i₃ (l le_rfl (l le_rfl h))) (i₄ h))
  | zeroBeta _ _ _ i₁ i₂ i₃ =>
      exact fun h => max_le_max (i₁ (l le_rfl h)) (max_le_max (i₂ h) (i₃ (l le_rfl (l le_rfl h))))
  | split _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ =>
      intro ν ν' h
      have hm := max_le_max (i₁ h) (max_le_max (i₂ (l (Nat.le_refl 0) h)) (i₅ h))
      exact Nat.add_le_add_right (max_le_max
        (max_le_max hm (max_le_max (i₂ (l hm h)) (i₃ (l hm h))))
        (i₄ (l hm (l hm h)))) 2
  | splitBeta _ _ _ _ _ _ i₁ i₂ i₃ i₄ i₅ i₆ =>
      intro ν ν' h
      have hm := max_le_max (i₁ h) (max_le_max (i₂ (l (Nat.le_refl 0) h))
        (max_le_max (i₅ h) (i₆ h)))
      exact Nat.add_le_add_right (max_le_max
        (max_le_max hm (max_le_max (i₂ (l hm h)) (i₃ (l hm h))))
        (i₄ (l hm (l hm h)))) 3
  | _ => exact fun _ => Nat.le_refl _

theorem depth_ren {k : Kind} (t : Exp S k) : ∀ (ρ : Nat → Nat) (ν : Nat → Nat),
    (t.ren ρ).depth ν = t.depth fun i => ν (ρ i) := by
  have l : ∀ (m : Nat) (ν : Nat → Nat) (ρ : Nat → Nat),
      (fun i => cons m ν (liftRen ρ i)) = cons m fun i => ν (ρ i) := fun m ν ρ => by
    funext i; cases i <;> rfl
  induction t <;> intro ρ ν <;> simp_all only [ren, depth]

theorem depth_subst {k : Kind} (t : Exp S k) : ∀ (σ : Nat → Tm S) (ν : Nat → Nat),
    (t.subst σ).depth ν = t.depth fun i => (σ i).depth ν := by
  have l : ∀ (m : Nat) (ν : Nat → Nat) (σ : Nat → Tm S),
      (fun i => (lift σ i).depth (cons m ν)) = cons m fun i => (σ i).depth ν := fun m ν σ => by
    funext i
    cases i with
    | zero => rfl
    | succ i => rw [lift_succ, wk, depth_ren]; rfl
  induction t <;> intro σ ν <;> simp_all only [subst, depth]

theorem depth_wk {k : Kind} (t : Exp S k) (m : Nat) (ν : Nat → Nat) :
    t.wk.depth (cons m ν) = t.depth ν := by rw [wk, depth_ren]; rfl

theorem depth_inst₂ {k : Kind} (t : Exp S k) (a b : Tm S) (ν : Nat → Nat) :
    (t.subst (inst₂ a b)).depth ν = t.depth (cons (b.depth ν) (cons (a.depth ν) ν)) := by
  rw [depth_subst]
  congr 1
  funext i
  rcases i with _ | _ | i <;> rfl

end Exp

namespace Tm

variable {n : Nat} {ν : Nat → Nat} {X B : Ty S} {a a' b c p q x z z' u h s : Tm S}

theorem depth_transport (hB : B.depth (cons 0 ν) ≤ n) (ha : a.depth ν ≤ n) (hb : b.depth ν ≤ n)
    (hp : p.depth ν ≤ n) (hx : x.depth ν ≤ n) : (transport B a b p x).depth ν ≤ n := by
  simp only [transport, Exp.depth, Exp.depth_wk, max_le_iff]
  exact ⟨hB, ⟨ha, hx⟩, hb, hp⟩

theorem depth_symm (hX : X.depth ν ≤ n) (ha : a.depth ν ≤ n) (hb : b.depth ν ≤ n)
    (hp : p.depth ν ≤ n) : (symm X a b p).depth ν ≤ n := by
  simp only [symm, Exp.depth, Exp.depth_wk, max_le_iff]
  exact ⟨⟨hX, Nat.zero_le _, ha⟩, ⟨ha, ha⟩, hb, hp⟩

theorem depth_trans (hX : X.depth ν ≤ n) (ha : a.depth ν ≤ n) (hb : b.depth ν ≤ n)
    (hc : c.depth ν ≤ n) (hp : p.depth ν ≤ n) (hq : q.depth ν ≤ n) :
    (trans X a b c p q).depth ν ≤ n := by
  simp only [trans, Exp.depth, Exp.depth_wk, max_le_iff]
  exact ⟨⟨hX, ha, Nat.zero_le _⟩, ⟨hb, hp⟩, hc, hq⟩

theorem cons_le {m m' : Nat} {ν ν' : Nat → Nat} (hm : m ≤ m') (h : ∀ i, ν i ≤ ν' i) (i : Nat) :
    cons m ν i ≤ cons m' ν' i := by
  cases i with
  | zero => exact hm
  | succ i => exact h i

theorem depth_map (hX : X.depth ν ≤ n) {m : Nat} (hu : u.depth (cons m (cons m ν)) ≤ n)
    (ha : a.depth ν ≤ m) (hmn : m ≤ n) (hb : b.depth ν ≤ n) (hp : p.depth ν ≤ n) :
    (map X u a b p).depth ν ≤ n := by
  have h₀ : u.depth (cons 0 (cons 0 ν)) ≤ n :=
    (u.depth_mono (cons_le (Nat.zero_le m) (cons_le (Nat.zero_le m) fun _ => le_rfl))).trans hu
  have h₁ : u.depth (cons (a.depth ν) (cons (a.depth ν) ν)) ≤ n :=
    (u.depth_mono (cons_le ha (cons_le ha fun _ => le_rfl))).trans hu
  simp only [map, Exp.depth, Exp.depth_wk, max_le_iff, Exp.depth_inst₂]
  exact ⟨⟨hX, h₁, h₀⟩, ⟨ha.trans hmn, h₁⟩, hb, hp⟩

/-- The common bound for all parts of the two computations of a pair. -/
theorem depth_map₂ (hX : X.depth ν ≤ n) {m : Nat} (hh : h.depth (cons m (cons m ν)) ≤ n)
    (hmn : m ≤ n) (hB : B.depth (cons 0 ν) ≤ m) (ha : a.depth ν ≤ m) (ha' : a'.depth ν ≤ m)
    (hp : p.depth ν ≤ m) (hz : z.depth ν ≤ m) (hz' : z'.depth ν ≤ m) (hq : q.depth ν ≤ m) :
    (map₂ X B h a a' p z z' q).depth ν ≤ n := by
  have at' : ∀ {a z : Tm S}, a.depth ν ≤ m → z.depth ν ≤ m → (at₂ h a z).depth ν ≤ n :=
    fun ha hz => by
      rw [Exp.depth_inst₂]
      exact (h.depth_mono (cons_le hz (cons_le ha fun _ => le_rfl))).trans hh
  have hw : B.wk.depth (cons 0 (cons 0 ν)) ≤ m := by rwa [Exp.depth_wk]
  have hj : (Exp.jBeta B.wk a z).depth ν ≤ m := by
    simp only [Exp.depth, max_le_iff]; exact ⟨hw, ha, hz⟩
  have t₀ := depth_transport hB ha ha (show (Exp.refl a).depth ν ≤ m from ha) hz
  have t₁ := depth_transport hB ha ha' hp hz
  have on₂ : ∀ {a : Tm S}, a.depth ν ≤ m → (onSnd h a).depth (cons m (cons m ν)) ≤ n :=
    fun ha => by
      rw [onSnd, Exp.depth_subst]
      refine (h.depth_mono (fun i => ?_)).trans hh
      rcases i with _ | _ | i
      · exact le_rfl
      · simp only [cons_succ, cons_zero, Exp.depth_wk]; exact ha
      · exact le_rfl
  have on₁ : (onFst B h a z).depth (cons m (cons m ν)) ≤ n := by
    rw [onFst, Exp.depth_subst]
    refine (h.depth_mono (fun i => ?_)).trans hh
    rcases i with _ | _ | i
    · refine depth_transport ?_ (by rwa [Exp.depth_wk, Exp.depth_wk]) le_rfl le_rfl
        (by rwa [Exp.depth_wk, Exp.depth_wk])
      rw [Exp.depth_ren, Exp.depth_ren]
      refine le_trans (le_of_eq (congrArg _ ?_)) hB
      funext i; cases i <;> rfl
    · exact le_rfl
    · exact le_rfl
  exact depth_trans hX (at' ha hz) (at' ha t₀) (at' ha' hz')
    (depth_symm hX (at' ha t₀) (at' ha hz)
      (depth_map hX (on₂ ha) t₀ hmn (hz.trans hmn) (hj.trans hmn)))
    (depth_trans hX (at' ha t₀) (at' ha' t₁) (at' ha' hz')
      (depth_map hX on₁ ha hmn (ha'.trans hmn) (hp.trans hmn))
      (depth_map hX (on₂ ha') t₁ hmn (hz'.trans hmn) (hq.trans hmn)))

variable {A : Ty S} {k : Nat}

theorem depth_obsBeta (hX : X.depth ν ≤ n) (hh : h.depth (cons k (cons k ν)) ≤ n) (hk : k ≤ n)
    (hB : B.depth (cons 0 ν) ≤ k) (hs : s.depth ν ≤ k) : (obsBeta X B h s).depth ν ≤ n := by
  have he : (eta B s).depth ν ≤ k := max_le hB (max_le hs hs)
  exact depth_map₂ hX hh hk hB he hs (max_le hB (max_le hs hs)) he hs (max_le hB (max_le hs hs))

theorem depth_pairVars (hB : B.depth (cons 0 ν) ≤ k) :
    (pairVars B).depth (cons k (cons k ν)) ≤ k := by
  refine max_le ?_ (max_le le_rfl le_rfl)
  rw [Exp.depth_ren, Exp.depth_ren]
  refine le_trans (le_of_eq (congrArg _ ?_)) hB
  funext i; cases i <;> rfl

theorem depth_onPair (hh : h.depth (cons k (cons k ν)) ≤ n) :
    (onPair h).depth (cons k (cons k ν)) ≤ n := by
  rw [onPair, Exp.depth_subst]
  refine (Exp.depth_mono h fun i => ?_).trans hh
  rcases i with _ | _ | i <;> exact le_rfl

/-- The two beta steps of a pair have a smaller depth than the eta step. -/
theorem depth_obsBeta_lt_pairEta (A B : Ty S) (s : Tm S) (ν : Nat → Nat) :
    (obsBeta (.sig A B) B (pairVars B) s).depth ν < (Exp.pairEta A B s).depth ν := by
  have hB : B.depth (cons 0 ν) ≤ max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact Nat.lt_succ_of_le (depth_obsBeta (max_le (le_max_left _ _) hB) (depth_pairVars hB) le_rfl
    hB ((le_max_right _ _).trans (le_max_right _ _)))

theorem depth_obsBeta_lt_triangle (A X B : Ty S) (h s : Tm S) (ν : Nat → Nat) :
    (obsBeta X B h s).depth ν < (Exp.triangle A X B h s).depth ν := by
  refine Nat.lt_succ_of_le (Nat.le_succ_of_le (depth_obsBeta
    (k := max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν))) ?_ ?_ ?_ ?_ ?_))
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem depth_obsEta_lt_triangle (A X B : Ty S) (h s : Tm S) (ν : Nat → Nat) :
    (obsEta A X B h s).depth ν < (Exp.triangle A X B h s).depth ν := by
  have hB : B.depth (cons 0 ν) ≤ max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hs : s.depth ν ≤ max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hm := (le_max_left (max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν)))
    (X.depth ν)).trans (le_max_left _ (h.depth (cons (max (A.depth ν) (max (B.depth (cons 0 ν))
      (s.depth ν))) (cons (max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν))) ν))))
  refine Nat.lt_succ_of_le (depth_map
    (m := max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν))) ?_ ?_ ?_ ?_ ?_ ?_)
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_succ _)
  · exact depth_onPair ((le_max_right _ _).trans (Nat.le_succ _))
  · exact max_le hB (max_le hs hs)
  · exact hm.trans (Nat.le_succ _)
  · exact (hs.trans hm).trans (Nat.le_succ _)
  · exact Nat.succ_le_succ hm

/-- The start of the path induction over the eta step. -/
abbrev etaStart (B : Ty S) (s : Tm S) : Tm S :=
  .refl ((onPair (pairVars B)).subst (inst₂ (eta B s) (.refl (eta B s))))

/-- The motive of `map X u a b p`. -/
abbrev mapMot (X : Ty S) (u a : Tm S) : Ty S :=
  .id X.wk.wk (u.subst (inst₂ a (.refl a))).wk.wk u

theorem depth_mapMot (hX : X.depth ν ≤ n) (hu : u.depth (cons k (cons k ν)) ≤ n)
    (ha : a.depth ν ≤ k) : (mapMot X u a).depth (cons 0 (cons 0 ν)) ≤ n := by
  simp only [Exp.depth, Exp.depth_wk, max_le_iff, Exp.depth_inst₂]
  exact ⟨hX, (u.depth_mono (cons_le ha (cons_le ha fun _ => le_rfl))).trans hu,
    (u.depth_mono (cons_le (Nat.zero_le k) (cons_le (Nat.zero_le k) fun _ => le_rfl))).trans hu⟩

theorem depth_mapStart (hu : u.depth (cons k (cons k ν)) ≤ n) (ha : a.depth ν ≤ k) :
    (u.subst (inst₂ a (.refl a))).depth ν ≤ n := by
  rw [Exp.depth_inst₂]
  exact (u.depth_mono (cons_le ha (cons_le ha fun _ => le_rfl))).trans hu

/-- The motive of the path induction over the eta step has a smaller depth than the eta step. -/
theorem depth_etaMot_lt (A B : Ty S) (s : Tm S) (ν : Nat → Nat) :
    (mapMot (.sig A B) (onPair (pairVars B)) (eta B s)).depth (cons 0 (cons 0 ν)) <
      (Exp.pairEta A B s).depth ν := by
  have hB : B.depth (cons 0 ν) ≤ max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hs := (le_max_right (B.depth (cons 0 ν)) (s.depth ν)).trans (le_max_right (A.depth ν) _)
  exact Nat.lt_succ_of_le (depth_mapMot (max_le (le_max_left _ _) hB)
    (depth_onPair (depth_pairVars hB)) (max_le hB (max_le hs hs)))

theorem depth_etaStart_lt (A B : Ty S) (s : Tm S) (ν : Nat → Nat) :
    (etaStart B s).depth ν < (Exp.pairEta A B s).depth ν := by
  have hB : B.depth (cons 0 ν) ≤ max (A.depth ν) (max (B.depth (cons 0 ν)) (s.depth ν)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hs := (le_max_right (B.depth (cons 0 ν)) (s.depth ν)).trans (le_max_right (A.depth ν) _)
  exact Nat.lt_succ_of_le (depth_mapStart (depth_onPair (depth_pairVars hB))
    (max_le hB (max_le hs hs)))

/-! ### Functions -/

variable {f f' : Tm S}

/-- The path that extensionality gives, applied to an argument, has a smaller depth than its
computation rule. -/
theorem depth_valueAt_lt (A B : Ty S) (f f' h a : Tm S) (ν : Nat → Nat) :
    (valueAt B f f' (.fnExt A B f f' h) a).depth ν < (Exp.fnExtBeta A B f f' h a).depth ν := by
  refine Nat.lt_succ_of_le (depth_map (m := f.depth ν) ?_ ?_ le_rfl ?_ ?_ ?_)
  · rw [Exp.depth_subst]
    refine (B.depth_mono (ν' := cons (a.depth ν) ν) fun i => ?_).trans ?_
    · cases i <;> exact le_rfl
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
  · simp only [Exp.depth, Exp.depth_wk, cons_succ, cons_zero]; omega
  · omega
  · omega
  · simp only [Exp.depth]; omega

/-- The path that extensionality gives for the trivial family has a smaller depth than its
computation rule. -/
theorem depth_extRefl_lt (A B : Ty S) (f : Tm S) (ν : Nat → Nat) :
    (Exp.fnExt A B f f (reflFam A B f)).depth ν < (Exp.fnExtRefl A B f).depth ν := by
  simp only [Exp.depth, reflFam, Exp.depth_wk, cons_zero]; omega

/-- The value of a path at a new variable is not deeper than the path. -/
theorem depth_valueVar {n : Nat} (hB : B.depth (cons 0 ν) ≤ n) (hf : f.depth ν ≤ n)
    (hf' : f'.depth ν ≤ n) (hp : p.depth ν ≤ n) : (valueVar B f f' p).depth (cons 0 ν) ≤ n := by
  refine depth_map (m := f.depth ν) ?_ ?_ (by rw [Exp.depth_wk]) hf (by rwa [Exp.depth_wk])
    (by rwa [Exp.depth_wk])
  · rw [Exp.depth_subst, Exp.depth_ren]
    refine le_trans (le_of_eq (congrArg _ ?_)) hB
    funext i; cases i <;> rfl
  · simp only [Exp.depth, Exp.depth_wk, cons_succ, cons_zero]
    exact max_le hf (Nat.zero_le _)

theorem depth_values {n : Nat} (hA : A.depth ν ≤ n) (hB : B.depth (cons 0 ν) ≤ n)
    (hf : f.depth ν ≤ n) (hf' : f'.depth ν ≤ n) (hp : p.depth ν ≤ n) :
    (values A B f f' p).depth ν ≤ n := by
  have := depth_valueVar hB hf hf' hp
  simp only [values, Exp.depth, Exp.depth_wk, cons_zero, max_le_iff] at this ⊢
  exact ⟨hA, ⟨hB, ⟨hf, Nat.zero_le _⟩, hf', Nat.zero_le _⟩, this⟩

/-- The path that extensionality gives for the values of `p` has a smaller depth than the step
`fnExtEta`. -/
theorem depth_fnExt_values_lt (A B : Ty S) (f f' p : Tm S) (ν : Nat → Nat) :
    (Exp.fnExt A B f f' (values A B f f' p)).depth ν < (Exp.fnExtEta A B f f' p).depth ν := by
  have := depth_values (n := max (max (A.depth ν) (B.depth (cons 0 ν)))
    (max (f.depth ν) (max (f'.depth ν) (p.depth ν)))) (A := A) (B := B) (f := f) (f' := f')
      (p := p) (ν := ν) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [Exp.depth]; omega

theorem depth_extEta_lt (A B : Ty S) (f f' p a : Tm S) (ν : Nat → Nat) :
    (extEta A B f f' p a).depth ν < (Exp.fnExtTriangle A B f f' p a).depth ν := by
  have hv := depth_fnExt_values_lt A B f f' p ν
  have hB : (B.subst (inst a)).depth ν = B.depth (cons (a.depth ν) ν) := by
    rw [Exp.depth_subst]; congr 1; funext i; cases i <;> rfl
  have k : ∀ m : Nat, (((B.ren (liftRen Nat.succ)).ren (liftRen Nat.succ)).subst
      (inst a.wk.wk)).depth (cons m (cons m ν)) = B.depth (cons (a.depth ν) ν) := fun m => by
    rw [Exp.depth_subst, Exp.depth_ren, Exp.depth_ren]
    congr 1; funext i
    cases i with
    | zero => simp only [liftRen_zero, cons_zero, Exp.depth_wk]
    | succ i => rfl
  simp only [Exp.depth] at hv ⊢
  refine Nat.lt_succ_of_le (depth_map
    (m := (Exp.fnExt A B f f' (values A B f f' p)).depth ν) ?_ ?_ le_rfl ?_ ?_ ?_)
  · simp only [Exp.depth, hB]; omega
  · refine depth_map (m := f.depth ν) (by rw [k]; omega) ?_ (by simp only [Exp.depth_wk]; omega)
      (by omega) (by simp only [Exp.depth_wk]; omega) ?_
    · simp only [Exp.depth, Exp.depth_wk, cons_succ, cons_zero]; omega
    · simp only [Exp.depth, cons_succ, cons_zero]; omega
  · simp only [Exp.depth]; omega
  · omega
  · simp only [Exp.depth]; omega

theorem depth_extEtaBeta_lt (A B : Ty S) (f f' p a : Tm S) (ν : Nat → Nat) :
    (extEtaBeta A B f f' p a).depth ν < (Exp.fnExtTriangle A B f f' p a).depth ν := by
  have hv := depth_values (n := max (max (A.depth ν) (B.depth (cons 0 ν)))
    (max (f.depth ν) (max (f'.depth ν) (p.depth ν)))) (A := A) (B := B) (f := f) (f' := f')
      (p := p) (ν := ν) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hw := depth_valueVar (n := max (max (A.depth ν) (B.depth (cons 0 ν)))
    (max (f.depth ν) (max (f'.depth ν) (p.depth ν)))) (B := B) (f := f) (f' := f')
      (p := p) (ν := ν) (by omega) (by omega) (by omega) (by omega)
  have hB : (B.subst (inst a)).depth ν = B.depth (cons (a.depth ν) ν) := by
    rw [Exp.depth_subst]; congr 1; funext i; cases i <;> rfl
  have hq := depth_valueAt_lt A B f f' (values A B f f' p) a ν
  have hr : (valueAt B f f' p a).depth ν ≤ max (max (max (A.depth ν) (B.depth (cons 0 ν)))
      (max (f.depth ν) (max (f'.depth ν) (p.depth ν)))) (max (a.depth ν)
        (B.depth (cons (a.depth ν) ν))) := by
    refine depth_map (m := f.depth ν) (by rw [hB]; omega) ?_ le_rfl (by omega) (by omega) (by omega)
    simp only [Exp.depth, Exp.depth_wk, cons_succ, cons_zero]; omega
  simp only [Exp.depth] at hq ⊢
  refine Nat.lt_succ_of_le (depth_trans ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (try simp only [Exp.depth, hB]) <;> omega

/-- The step `fnExtBeta` for the family of the trivial paths. -/
theorem depth_ruleOne_lt (A B : Ty S) (f a : Tm S) (ν : Nat → Nat) :
    (Exp.fnExtBeta A B f f (reflFam A B f) a).depth ν <
      (Exp.fnExtReflTriangle A B f a).depth ν := by
  simp only [Exp.depth, reflFam, Exp.depth_wk, cons_zero]; omega

/-- The path that the simple value rule gives for this family. -/
theorem depth_valueRuleRefl_lt (A B : Ty S) (f a : Tm S) (ν : Nat → Nat) :
    (valueRuleRefl A B f a).depth ν < (Exp.fnExtReflTriangle A B f a).depth ν := by
  have hB : (B.subst (inst a)).depth ν = B.depth (cons (a.depth ν) ν) := by
    rw [Exp.depth_subst]; congr 1; funext i; cases i <;> rfl
  have hB' : ∀ m : Nat, (((B.ren (liftRen Nat.succ)).ren (liftRen Nat.succ)).subst
      (inst a.wk.wk)).depth (cons m (cons m ν)) = B.depth (cons (a.depth ν) ν) := fun m => by
    rw [Exp.depth_subst, Exp.depth_ren, Exp.depth_ren]
    congr 1; funext i
    cases i with
    | zero => simp only [liftRen_zero, cons_zero, Exp.depth_wk]
    | succ i => rfl
  have hr : (reflFam A B f).depth ν ≤ max (max (A.depth ν) (B.depth (cons 0 ν))) (f.depth ν) := by
    simp only [reflFam, Exp.depth, Exp.depth_wk, cons_zero]; omega
  have hv : ∀ {q : Tm S} {n : Nat}, q.depth ν ≤ n → max (max (max (A.depth ν)
      (B.depth (cons 0 ν))) (f.depth ν)) (max (a.depth ν) (B.depth (cons (a.depth ν) ν))) ≤ n →
      (valueAt B f f q a).depth ν ≤ n := fun {q n} hq hn => by
    refine depth_map (m := f.depth ν) (by rw [hB]; omega) ?_ le_rfl (by omega) (by omega) hq
    simp only [Exp.depth, Exp.depth_wk, cons_succ, cons_zero]; omega
  have hP : ∀ {n : Nat}, max (max (max (A.depth ν)
      (B.depth (cons 0 ν))) (f.depth ν)) (max (a.depth ν) (B.depth (cons (a.depth ν) ν))) ≤ n →
      (Ty.pathsAt B f f a).depth ν ≤ n := fun hn => by
    simp only [Ty.pathsAt, Exp.depth, hB]; omega
  have hR : (Exp.refl f).depth ν = f.depth ν := rfl
  have hE : (Exp.fnExt A B f f (reflFam A B f)).depth ν ≤ max (max (max (A.depth ν)
      (B.depth (cons 0 ν))) (f.depth ν)) (max (a.depth ν) (B.depth (cons (a.depth ν) ν))) + 2 := by
    simp only [Exp.depth]; omega
  have hS : (Exp.fnExtRefl A B f).depth ν ≤ max (max (max (A.depth ν)
      (B.depth (cons 0 ν))) (f.depth ν)) (max (a.depth ν) (B.depth (cons (a.depth ν) ν))) + 2 := by
    simp only [Exp.depth]; omega
  refine Nat.lt_of_le_of_lt (m := max (max (max (A.depth ν)
      (B.depth (cons 0 ν))) (f.depth ν)) (max (a.depth ν) (B.depth (cons (a.depth ν) ν))) + 2) ?_
        (by simp only [Exp.depth]; omega)
  generalize hN : max (max (max (A.depth ν) (B.depth (cons 0 ν))) (f.depth ν))
    (max (a.depth ν) (B.depth (cons (a.depth ν) ν))) = N at *
  have hρ : (Exp.app (reflFam A B f) a).depth ν ≤ N + 2 := by simp only [Exp.depth]; omega
  refine depth_trans (hP (by omega)) (hv hE (by omega)) (hv (by omega) (by omega)) hρ ?_ ?_
  · refine depth_map (m := N + 2) (hP (by omega)) ?_ hE le_rfl (by omega) hS
    refine depth_map (m := N + 2) (by rw [hB']; omega) ?_ (by simp only [Exp.depth_wk]; omega)
      le_rfl (by simp only [Exp.depth_wk]; omega) ?_
    · simp only [Exp.depth, Exp.depth_wk, cons_succ, cons_zero]; omega
    · simp only [Exp.depth, cons_succ, cons_zero]; omega
  · refine depth_trans (hP (by omega)) (hv (by omega) (by omega))
      (by simp only [Exp.depth]; omega) hρ ?_ ?_
    · simp only [Exp.depth, Exp.depth_wk, hB, cons_succ, cons_zero]; omega
    · refine depth_symm (hP (by omega)) hρ (by simp only [Exp.depth]; omega) ?_
      simp only [Exp.depth, Exp.depth_wk, cons_zero]; omega

/-- The point `y x`, for an end `y` of a path of functions and an argument `x`. -/
abbrev argApp : Tm S := .app (.var 1) (.var 2)

theorem depth_extMot_lt (A B : Ty S) (f f' h : Tm S) (ν : Nat → Nat) :
    (mapMot B argApp f.wk).depth (cons 0 (cons 0 (cons 0 ν))) <
      (Exp.fnExt A B f f' h).depth ν := by
  refine Nat.lt_succ_of_le (depth_mapMot (k := f.depth ν) ?_ ?_ ?_)
  · omega
  · simp only [Exp.depth, cons_succ, cons_zero]; omega
  · rw [Exp.depth_wk]

end Tm

theorem depth_quote {v w : G.Vertex} (p : BasePath G v w) (ν : Nat → Nat) :
    (quote S p).depth ν = 0 := by
  have h : ∀ {v w : G.Vertex} (p : BasePath G v w), (quote S p).depth ν ≤ 0 := by
    intro v w p
    induction p with
    | edge e => exact le_rfl
    | refl v => exact le_rfl
    | symm p ih => exact Tm.depth_symm (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0) ih
    | trans p q ih ih' =>
        exact Tm.depth_trans (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0) ih ih'
  exact Nat.le_zero.1 (h p)

end ComputationalPaths.DependentPath
