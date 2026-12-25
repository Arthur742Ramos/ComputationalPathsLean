/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.LensSpace
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Lens spaces: the relator `loopᵖ` on raw loops, and ℤ/p

`LensStep p q` writes the relator `loopᵖ → refl` of the lens space `L(p, q)` as a relation
between raw paths of the one-point type `LensSpace p q`, closed under composition on both
sides.

`LensStep` and `RwEq` are different relations.  `LensStep` keeps the length of the trace
modulo `p`, and for `p > 0` the quotient by it is ℤ/p (`lensStepQuotEquivZp`); for `1 < p` it
separates the loop from the constant path.  `RwEq` relates any two loops of this type.  A raw
loop of a one-point type is determined by the length of its trace (`lensLoop_ext`), so the
quotient by `LensStep` is the monoid of trace lengths modulo the relator.  It is not a
computation of the fundamental group of a space, and `q` plays no part.

## Key Results

- `LensStep`: the relation `loopᵖ → refl`.
- `lensRelation`, `lensRelation_congr_prefix`, `lensRelation_congr_suffix`.
- `LensStep.length_mod`: a step keeps the length of the trace modulo `p`.
- `lensStepQuotEquivZp`: raw loops up to `LensStep` are ℤ/p.
- `lensStepQuotEquivZp_trans`: composition goes to addition modulo `p`.
- `lensLoop_ne_refl_step`: for `1 < p` the loop is not related to `refl`.

## References

- Hatcher, "Algebraic Topology", §1.2
- de Queiroz et al., "Propositional equality, identity types,
  and direct computational paths"
-/

namespace ComputationalPaths
namespace Path
namespace CompPath
namespace LensSpaceStep

/-! ## The lens space loop generator -/

/-- The fundamental loop at the lens space basepoint. -/
@[simp] noncomputable def lensLoop (p q : Nat) : lensSpaceLoopSpace p q :=
  lensSpaceLoop p q

/-- Power of the fundamental loop. -/
@[simp] noncomputable def lensLoopNPow (p q : Nat) : Nat → lensSpaceLoopSpace p q
  | 0 => Path.refl (lensSpaceBase p q)
  | Nat.succ n => Path.trans (lensLoopNPow p q n) (lensLoop p q)

/-! ## The LensStep relation -/

/-- Atomic rewrite step for the lens space relation.
    Encodes `loop^p = refl` for a given p. -/
inductive LensStep (p q : Nat) :
    lensSpaceLoopSpace p q → lensSpaceLoopSpace p q → Prop
  /-- The fundamental relation: `loop^p → refl`. -/
  | relation : LensStep p q (lensLoopNPow p q p) (Path.refl (lensSpaceBase p q))
  /-- Left congruence. -/
  | congr_left {s t : lensSpaceLoopSpace p q} (r : lensSpaceLoopSpace p q) :
      LensStep p q s t → LensStep p q (Path.trans s r) (Path.trans t r)
  /-- Right congruence. -/
  | congr_right (s : lensSpaceLoopSpace p q) {t u : lensSpaceLoopSpace p q} :
      LensStep p q t u → LensStep p q (Path.trans s t) (Path.trans s u)

/-! ## The p-fold relation -/

/-- The fundamental relation: `loop^p = refl` (as a LensStep). -/
theorem lensRelation (p q : Nat) :
    LensStep p q (lensLoopNPow p q p) (Path.refl (lensSpaceBase p q)) :=
  LensStep.relation

/-- Prefixing the relation by `loop^n` preserves LensStep rewriting. -/
theorem lensRelation_congr_prefix (p q n : Nat) :
    LensStep p q
      (Path.trans (lensLoopNPow p q n) (lensLoopNPow p q p))
      (Path.trans (lensLoopNPow p q n) (Path.refl (lensSpaceBase p q))) :=
  LensStep.congr_right (lensLoopNPow p q n) (lensRelation p q)

/-- Suffixing the relation by `loop^n` preserves LensStep rewriting. -/
theorem lensRelation_congr_suffix (p q n : Nat) :
    LensStep p q
      (Path.trans (lensLoopNPow p q p) (lensLoopNPow p q n))
      (Path.trans (Path.refl (lensSpaceBase p q)) (lensLoopNPow p q n)) :=
  LensStep.congr_left (lensLoopNPow p q n) (lensRelation p q)

/-! ## Raw loops up to `LensStep` -/

/-- A raw loop of the one-point type is determined by the length of its trace. -/
theorem lensLoop_ext {p q : Nat} {l l' : lensSpaceLoopSpace p q}
    (h : l.steps.length = l'.steps.length) : l = l' := by
  obtain ⟨s, hs⟩ := l
  obtain ⟨t, ht⟩ := l'
  have key : s = t := by
    refine List.ext_getElem h fun i _ _ => ?_
    generalize s[i] = x
    generalize t[i] = y
    obtain ⟨⟨⟩, ⟨⟩, _⟩ := x
    obtain ⟨⟨⟩, ⟨⟩, _⟩ := y
    rfl
  subst key
  rfl

/-- The `n`-th power has `n` steps. -/
theorem lensLoopNPow_length (p q n : Nat) : (lensLoopNPow p q n).steps.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((lensLoopNPow p q n).steps ++ (lensLoop p q).steps).length = n + 1
    rw [List.length_append, ih]
    rfl

/-- The powers used here are those of `LensSpace.lean`, where `lensSpaceLoopPow_add` gives
the power of a sum. -/
theorem lensLoopNPow_eq_lensSpaceLoopPow (p q n : Nat) :
    lensLoopNPow p q n = lensSpaceLoopPow p q n :=
  lensLoop_ext (by rw [lensLoopNPow_length, lensSpaceLoopPow_length])

/-- A step keeps the length of the trace modulo `p`. -/
theorem LensStep.length_mod {p q : Nat} {s t : lensSpaceLoopSpace p q}
    (h : LensStep p q s t) : s.steps.length % p = t.steps.length % p := by
  induction h with
  | relation =>
    rw [lensLoopNPow_length, Nat.mod_self]
    exact (Nat.zero_mod p).symm
  | congr_left r _ ih =>
    simp only [Path.trans, List.length_append]
    rw [Nat.add_mod, ih, ← Nat.add_mod]
  | congr_right r _ ih =>
    simp only [Path.trans, List.length_append]
    rw [Nat.add_mod, ih, ← Nat.add_mod]

/-- **Raw loops up to `LensStep` are ℤ/p**, by the length of the trace modulo `p`. -/
noncomputable def lensStepQuotEquivZp (p q : Nat) (hp : 0 < p) :
    SimpleEquiv (Quot (LensStep p q)) (Zp p) where
  toFun := Quot.lift (fun l => ⟨l.steps.length % p, Nat.mod_lt _ hp⟩)
    fun _ _ h => Fin.ext h.length_mod
  invFun := fun x => Quot.mk _ (lensLoopNPow p q x.val)
  left_inv := by
    have key : ∀ (n : Nat) (l : lensSpaceLoopSpace p q), l.steps.length = n →
        Quot.mk (LensStep p q) (lensLoopNPow p q (n % p)) = Quot.mk _ l := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro l hl
        by_cases hn : n < p
        · exact _root_.congrArg _ (lensLoop_ext (by
            rw [lensLoopNPow_length, Nat.mod_eq_of_lt hn, hl]))
        · let r : lensSpaceLoopSpace p q := Path.mk (l.steps.drop p) rfl
          have hr : r.steps.length = n - p := by
            show (l.steps.drop p).length = n - p
            rw [List.length_drop, hl]
          have h1 : l = Path.trans (lensLoopNPow p q p) r := lensLoop_ext (by
            show _ = ((lensLoopNPow p q p).steps ++ r.steps).length
            rw [List.length_append, lensLoopNPow_length, hr, hl]
            omega)
          have h2 : Path.trans (Path.refl (lensSpaceBase p q)) r = r := lensLoop_ext rfl
          have h3 : Quot.mk (LensStep p q) l = Quot.mk _ r := by
            have h4 := Quot.sound (LensStep.congr_left r (lensRelation p q))
            rwa [← h1, h2] at h4
          rw [h3, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hn)]
          exact ih (n - p) (by omega) r hr
    intro x
    induction x using Quot.ind with
    | _ l => exact key _ l rfl
  right_inv := fun x => Fin.ext (by
    show (lensLoopNPow p q x.val).steps.length % p = x.val
    rw [lensLoopNPow_length, Nat.mod_eq_of_lt x.isLt])

/-- The equivalence takes composition of raw loops to addition modulo `p`. -/
theorem lensStepQuotEquivZp_trans (p q : Nat) (hp : 0 < p) (a b : lensSpaceLoopSpace p q) :
    ((lensStepQuotEquivZp p q hp).toFun (Quot.mk _ (Path.trans a b))).val =
      (((lensStepQuotEquivZp p q hp).toFun (Quot.mk _ a)).val +
        ((lensStepQuotEquivZp p q hp).toFun (Quot.mk _ b)).val) % p := by
  show (a.steps ++ b.steps).length % p = (a.steps.length % p + b.steps.length % p) % p
  rw [List.length_append, Nat.add_mod]

/-- For `1 < p`, `LensStep` separates the loop from the constant path, although the two are
`RwEq`. -/
theorem lensLoop_ne_refl_step (p q : Nat) (hp : 1 < p) :
    Quot.mk (LensStep p q) (lensLoop p q) ≠ Quot.mk _ (Path.refl (lensSpaceBase p q)) := by
  intro h
  have h' := _root_.congrArg
    (fun x => ((lensStepQuotEquivZp p q (by omega)).toFun x).val) h
  change 1 % p = 0 % p at h'
  rw [Nat.mod_eq_of_lt hp, Nat.zero_mod] at h'
  omega

end LensSpaceStep
end CompPath
end Path
end ComputationalPaths
