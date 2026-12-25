/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Algebra.BraidGroups

/-!
# Positive braid words

Words in the generators of the positive braid monoid, rewriting by the two braid
relations, and what follows from it.

- A step can be reversed, so `BraidPath` is an equivalence relation, and it is
  compatible with concatenation.
- Equivalent words have the same length, and the same value under every
  representation `BraidGroups.BraidRep` of the braid relations in a group.
- `LeftDiv` is reflexive, transitive and antisymmetric up to `BraidPath`.
- The Garside word `garsideWord n` is divisible on the left by every generator.
  Its left divisors are called simple. A simple word is no longer than the
  Garside word, and for two generators `σ₀σ₀` is not simple.

Generators are numbered from 0.

## References

- Garside, "The braid group and other groups" (1969)
- Dehornoy et al., "Foundations of Garside Theory" (2015)
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace GarsidesDeep

universe u

/-! ## Words -/

/-- The generators `σ_i` of the positive braid monoid on `n + 1` strands;
there are `n` of them. -/
structure BraidGen (n : Nat) where
  idx : Fin n
deriving DecidableEq, Repr

/-- A positive braid word is a list of generators. -/
abbrev BraidWord (n : Nat) := List (BraidGen n)

/-! ## Rewriting steps -/

/-- One braid relation applied anywhere inside a word.
    `comm`  :  `σ_i σ_j → σ_j σ_i`         (`|i - j| ≥ 2`)
    `braid` :  `σ_i σ_j σ_i → σ_j σ_i σ_j` (`|i - j| = 1`) -/
inductive BraidStep (n : Nat) : BraidWord n → BraidWord n → Type where
  | comm (pre suf : BraidWord n) (g h : BraidGen n)
      (hfar : (g.idx : Nat) + 2 ≤ (h.idx : Nat) ∨ (h.idx : Nat) + 2 ≤ (g.idx : Nat)) :
      BraidStep n (pre ++ [g, h] ++ suf) (pre ++ [h, g] ++ suf)
  | braid (pre suf : BraidWord n) (g h : BraidGen n)
      (hnear : (g.idx : Nat) + 1 = (h.idx : Nat) ∨ (h.idx : Nat) + 1 = (g.idx : Nat)) :
      BraidStep n (pre ++ [g, h, g] ++ suf) (pre ++ [h, g, h] ++ suf)

/-- Both relations are symmetric in the two generators, so a step can be
reversed. -/
def BraidStep.symm {n : Nat} {a b : BraidWord n} (s : BraidStep n a b) : BraidStep n b a :=
  match s with
  | .comm pre suf g h hfar => .comm pre suf h g (Or.symm hfar)
  | .braid pre suf g h hnear => .braid pre suf h g (Or.symm hnear)

/-- Finite sequences of braid steps. -/
inductive BraidPath (n : Nat) : BraidWord n → BraidWord n → Prop where
  | refl (w : BraidWord n) : BraidPath n w w
  | step {w₁ w₂ w₃ : BraidWord n}
      (s : BraidStep n w₁ w₂) (p : BraidPath n w₂ w₃) :
      BraidPath n w₁ w₃

/-! ## Operations on braid paths -/

/-- A single step as a path. -/
theorem BraidStep.toPath {n : Nat} {a b : BraidWord n} (s : BraidStep n a b) :
    BraidPath n a b :=
  .step s (.refl _)

/-- Transitivity of braid paths. -/
theorem BraidPath.trans {n : Nat} {a b c : BraidWord n}
    (p : BraidPath n a b) (q : BraidPath n b c) : BraidPath n a c := by
  induction p with
  | refl _ => exact q
  | step s _ ih => exact BraidPath.step s (ih q)

/-- Symmetry of braid paths. -/
theorem BraidPath.symm {n : Nat} {a b : BraidWord n}
    (p : BraidPath n a b) : BraidPath n b a := by
  induction p with
  | refl _ => exact .refl _
  | step s _ ih => exact ih.trans s.symm.toPath

/-- Prepending a common prefix preserves paths. -/
theorem BraidPath.congrArg_prepend {n : Nat} (pfx : BraidWord n)
    {a b : BraidWord n} (p : BraidPath n a b) :
    BraidPath n (pfx ++ a) (pfx ++ b) := by
  induction p with
  | refl _ => exact BraidPath.refl _
  | step s _rest ih =>
    cases s with
    | comm pre suf g h hfar =>
      have h1 : pfx ++ (pre ++ [g, h] ++ suf) = (pfx ++ pre) ++ [g, h] ++ suf := by
        simp [List.append_assoc]
      have h2 : pfx ++ (pre ++ [h, g] ++ suf) = (pfx ++ pre) ++ [h, g] ++ suf := by
        simp [List.append_assoc]
      rw [h1]; rw [h2] at ih
      exact BraidPath.step (BraidStep.comm (pfx ++ pre) suf g h hfar) ih
    | braid pre suf g h hnear =>
      have h1 : pfx ++ (pre ++ [g, h, g] ++ suf) = (pfx ++ pre) ++ [g, h, g] ++ suf := by
        simp [List.append_assoc]
      have h2 : pfx ++ (pre ++ [h, g, h] ++ suf) = (pfx ++ pre) ++ [h, g, h] ++ suf := by
        simp [List.append_assoc]
      rw [h1]; rw [h2] at ih
      exact BraidPath.step (BraidStep.braid (pfx ++ pre) suf g h hnear) ih

/-- Appending a common suffix preserves paths. -/
theorem BraidPath.congrArg_append {n : Nat} (sfx : BraidWord n)
    {a b : BraidWord n} (p : BraidPath n a b) :
    BraidPath n (a ++ sfx) (b ++ sfx) := by
  induction p with
  | refl _ => exact BraidPath.refl _
  | step s _rest ih =>
    cases s with
    | comm pre suf g h hfar =>
      have h1 : (pre ++ [g, h] ++ suf) ++ sfx = pre ++ [g, h] ++ (suf ++ sfx) := by
        simp [List.append_assoc]
      have h2 : (pre ++ [h, g] ++ suf) ++ sfx = pre ++ [h, g] ++ (suf ++ sfx) := by
        simp [List.append_assoc]
      rw [h1]; rw [h2] at ih
      exact BraidPath.step (BraidStep.comm pre (suf ++ sfx) g h hfar) ih
    | braid pre suf g h hnear =>
      have h1 : (pre ++ [g, h, g] ++ suf) ++ sfx = pre ++ [g, h, g] ++ (suf ++ sfx) := by
        simp [List.append_assoc]
      have h2 : (pre ++ [h, g, h] ++ suf) ++ sfx = pre ++ [h, g, h] ++ (suf ++ sfx) := by
        simp [List.append_assoc]
      rw [h1]; rw [h2] at ih
      exact BraidPath.step (BraidStep.braid pre (suf ++ sfx) g h hnear) ih

/-- Concatenation respects braid paths. -/
theorem BraidPath.congr_concat {n : Nat}
    {a a' b b' : BraidWord n}
    (pa : BraidPath n a a') (pb : BraidPath n b b') :
    BraidPath n (a ++ b) (a' ++ b') :=
  BraidPath.trans (BraidPath.congrArg_append b pa) (BraidPath.congrArg_prepend a' pb)

/-! ## Word length -/

/-- Commutation steps preserve word length. -/
theorem comm_step_preserves_length {n : Nat} (pre suf : BraidWord n)
    (g h : BraidGen n) :
    (pre ++ [g, h] ++ suf).length = (pre ++ [h, g] ++ suf).length := by
  simp [List.length_append]

/-- Braid relation steps preserve word length. -/
theorem braid_step_preserves_length {n : Nat} (pre suf : BraidWord n)
    (g h : BraidGen n) :
    (pre ++ [g, h, g] ++ suf).length = (pre ++ [h, g, h] ++ suf).length := by
  simp [List.length_append]

/-- Any braid step preserves word length. -/
theorem BraidStep.preserves_length {n : Nat} {a b : BraidWord n}
    (s : BraidStep n a b) : a.length = b.length := by
  cases s with
  | comm pre suf g h _ => exact comm_step_preserves_length pre suf g h
  | braid pre suf g h _ => exact braid_step_preserves_length pre suf g h

/-- A braid path preserves word length. -/
theorem BraidPath.preserves_length {n : Nat} {a b : BraidWord n}
    (p : BraidPath n a b) : a.length = b.length := by
  induction p with
  | refl _ => rfl
  | step s _ ih => exact Eq.trans s.preserves_length ih

/-- A braid path gives a computational path between the two word lengths. -/
noncomputable def BraidPath.lengthPath
    {n : Nat} {a b : BraidWord n} (p : BraidPath n a b) :
    ComputationalPaths.Path a.length b.length :=
  ComputationalPaths.Path.stepChain p.preserves_length

/-! ## Values in a group -/

/-- A positive word as a word of `BraidGroups`, with every crossing positive. -/
def toSigned {n : Nat} (w : BraidWord n) : BraidGroups.BraidWord n :=
  w.map (fun g => (g.idx, true))

/-- A positive braid step keeps the value of the word under every
representation of the braid relations. -/
noncomputable def BraidStep.evalPath {n : Nat} {G : Type u} [Group G]
    (ρ : BraidGroups.BraidRep n G) {a b : BraidWord n} (s : BraidStep n a b) :
    ComputationalPaths.Path (ρ.eval (toSigned a)) (ρ.eval (toSigned b)) := by
  cases s with
  | comm pre suf g h hfar =>
      simp only [toSigned, List.map_append, List.map_cons, List.append_assoc,
        List.cons_append, List.nil_append]
      by_cases hgh : (g.idx : Nat) + 2 ≤ (h.idx : Nat)
      · exact (BraidGroups.BraidStep.far _ _ g.idx h.idx hgh).evalPath ρ
      · exact ComputationalPaths.Path.symm
          ((BraidGroups.BraidStep.far _ _ h.idx g.idx (hfar.resolve_left hgh)).evalPath ρ)
  | braid pre suf g h hnear =>
      simp only [toSigned, List.map_append, List.map_cons, List.append_assoc,
        List.cons_append, List.nil_append]
      by_cases hgh : (g.idx : Nat) + 1 = (h.idx : Nat)
      · exact (BraidGroups.BraidStep.braid _ _ g.idx h.idx hgh.symm).evalPath ρ
      · exact ComputationalPaths.Path.symm
          ((BraidGroups.BraidStep.braid _ _ h.idx g.idx
            (hnear.resolve_left hgh).symm).evalPath ρ)

/-- Equivalent positive words have the same value. -/
noncomputable def BraidPath.evalPath {n : Nat} {G : Type u} [Group G]
    (ρ : BraidGroups.BraidRep n G) {a b : BraidWord n} (p : BraidPath n a b) :
    ComputationalPaths.Path (ρ.eval (toSigned a)) (ρ.eval (toSigned b)) :=
  ComputationalPaths.Path.stepChain (by
    induction p with
    | refl _ => rfl
    | step s _ ih => exact (s.evalPath ρ).toEq.trans ih)

/-! ## Left divisibility -/

/-- `a` divides `b` on the left if some `a ++ c` is equivalent to `b`. -/
def LeftDiv (n : Nat) (a b : BraidWord n) : Prop :=
  ∃ c : BraidWord n, BraidPath n (a ++ c) b

/-- Reflexivity of left divisibility. -/
theorem LeftDiv.refl (n : Nat) (a : BraidWord n) : LeftDiv n a a :=
  ⟨[], by rw [List.append_nil]; exact .refl _⟩

/-- The empty word divides everything. -/
theorem LeftDiv.empty_divides (n : Nat) (a : BraidWord n) : LeftDiv n [] a :=
  ⟨a, .refl _⟩

/-- Left divisibility is transitive. -/
theorem LeftDiv.trans {n : Nat} {a b c : BraidWord n}
    (hab : LeftDiv n a b) (hbc : LeftDiv n b c) : LeftDiv n a c := by
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hbc
  refine ⟨x ++ y, ?_⟩
  rw [← List.append_assoc]
  exact (hx.congrArg_append y).trans hy

/-- Left divisibility is antisymmetric up to `BraidPath`: by the lengths, both
quotients are empty. -/
theorem LeftDiv.antisymm {n : Nat} {a b : BraidWord n}
    (hab : LeftDiv n a b) (hba : LeftDiv n b a) : BraidPath n a b := by
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hba
  have h1 := hx.preserves_length
  have h2 := hy.preserves_length
  rw [List.length_append] at h1 h2
  have h3 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst h3
  rwa [List.append_nil] at hx

/-! ## The Garside word -/

/-- The same word with one more generator available above. -/
def lift {n : Nat} (w : BraidWord n) : BraidWord (n + 1) :=
  w.map (fun g => ⟨g.idx.castSucc⟩)

/-- The word with every index raised by one. -/
def shift {n : Nat} (w : BraidWord n) : BraidWord (n + 1) :=
  w.map (fun g => ⟨g.idx.succ⟩)

/-- The descending word `σ_{n-1} σ_{n-2} ⋯ σ_0` in all `n` generators. -/
def descendingWord : (n : Nat) → BraidWord n
  | 0 => []
  | n + 1 => ⟨Fin.last n⟩ :: lift (descendingWord n)

/-- The Garside word in `n` generators: the descending words in one, two, up to
`n` generators, one after the other. -/
def garsideWord : (n : Nat) → BraidWord n
  | 0 => []
  | n + 1 => lift (garsideWord n) ++ descendingWord (n + 1)

/-- A braid step stays a braid step after `lift`. -/
theorem BraidStep.lift_path {n : Nat} {a b : BraidWord n} (s : BraidStep n a b) :
    BraidPath (n + 1) (lift a) (lift b) := by
  cases s with
  | comm pre suf g h hfar =>
      simp only [lift, List.map_append, List.map_cons, List.map_nil]
      exact (BraidStep.comm _ _ _ _ (by simpa using hfar)).toPath
  | braid pre suf g h hnear =>
      simp only [lift, List.map_append, List.map_cons, List.map_nil]
      exact (BraidStep.braid _ _ _ _ (by simpa using hnear)).toPath

/-- `lift` preserves braid paths. -/
theorem BraidPath.lift_path {n : Nat} {a b : BraidWord n} (p : BraidPath n a b) :
    BraidPath (n + 1) (lift a) (lift b) := by
  induction p with
  | refl _ => exact .refl _
  | step s _ ih => exact s.lift_path.trans ih

/-- A generator that is far from every letter of a word moves past it. -/
theorem commute_far {n : Nat} (g : BraidGen n) (w : BraidWord n)
    (hw : ∀ h ∈ w, (g.idx : Nat) + 2 ≤ (h.idx : Nat) ∨ (h.idx : Nat) + 2 ≤ (g.idx : Nat)) :
    BraidPath n (g :: w) (w ++ [g]) := by
  induction w with
  | nil => exact .refl _
  | cons h w ih =>
      have s : BraidStep n (g :: h :: w) (h :: g :: w) :=
        .comm [] w g h (hw h List.mem_cons_self)
      exact .step s
        ((ih fun x hx => hw x (List.mem_cons_of_mem h hx)).congrArg_prepend [h])

/-- Moving a generator through the descending word lowers its index by one:
`δ σ_{j+1} ≡ σ_j δ`. -/
theorem descendingWord_gen : (n : Nat) → (j : Fin n) →
    BraidPath (n + 1) (descendingWord (n + 1) ++ [⟨j.succ⟩])
      (⟨j.castSucc⟩ :: descendingWord (n + 1))
  | 0, j => j.elim0
  | n + 1, j => by
      induction j using Fin.lastCases with
      | last =>
          rw [Fin.succ_last]
          let top : BraidGen (n + 2) := ⟨Fin.last (n + 1)⟩
          let mid : BraidGen (n + 2) := ⟨(Fin.last n).castSucc⟩
          let low : BraidWord (n + 2) := lift (lift (descendingWord n))
          have hfar : BraidPath (n + 2) (top :: low) (low ++ [top]) := by
            refine commute_far top low fun h hh => Or.inr ?_
            simp only [low, lift, List.map_map, List.mem_map] at hh
            obtain ⟨x, _, rfl⟩ := hh
            have := x.idx.isLt
            simp only [top, Function.comp_apply, Fin.val_castSucc, Fin.val_last]
            omega
          have s : BraidStep (n + 2) (top :: mid :: top :: low) (mid :: top :: mid :: low) :=
            .braid [] low top mid (Or.inr (by simp [top, mid]))
          show BraidPath (n + 2) (top :: mid :: (low ++ [top])) (mid :: top :: mid :: low)
          exact (hfar.symm.congrArg_prepend [top, mid]).trans s.toPath
      | cast j =>
          rw [Fin.succ_castSucc]
          let top : BraidGen (n + 2) := ⟨Fin.last (n + 1)⟩
          let g : BraidGen (n + 2) := ⟨j.castSucc.castSucc⟩
          have ih := (descendingWord_gen n j).lift_path
          have s : BraidStep (n + 2) (top :: g :: lift (descendingWord (n + 1)))
              (g :: top :: lift (descendingWord (n + 1))) := by
            refine .comm [] (lift (descendingWord (n + 1))) top g (Or.inr ?_)
            have := j.isLt
            simp only [top, g, Fin.val_castSucc, Fin.val_last]
            omega
          have e : descendingWord (n + 2) ++ [⟨j.succ.castSucc⟩] =
              [top] ++ lift (descendingWord (n + 1) ++ [⟨j.succ⟩]) := by
            simp [descendingWord, lift, top]
          rw [e]
          exact (ih.congrArg_prepend [top]).trans s.toPath

/-- A whole word moves through the descending word: `δ (shift u) ≡ (lift u) δ`. -/
theorem descendingWord_shift {n : Nat} (u : BraidWord n) :
    BraidPath (n + 1) (descendingWord (n + 1) ++ shift u)
      (lift u ++ descendingWord (n + 1)) := by
  induction u with
  | nil =>
      simp only [shift, lift, List.map_nil, List.append_nil, List.nil_append]
      exact .refl _
  | cons g u ih =>
      have h1 := (descendingWord_gen n g.idx).congrArg_append (shift u)
      rw [List.append_assoc] at h1
      exact h1.trans (ih.congrArg_prepend [⟨g.idx.castSucc⟩])

/-- Every generator divides the Garside word on the left. -/
theorem generator_leftDiv_garsideWord :
    (n : Nat) → (i : Fin n) → LeftDiv n [⟨i⟩] (garsideWord n)
  | 0, i => i.elim0
  | n + 1, i => by
      induction i using Fin.lastCases with
      | last =>
          exact ⟨lift (descendingWord n) ++ shift (garsideWord n),
            descendingWord_shift (garsideWord n)⟩
      | cast i =>
          obtain ⟨c, hc⟩ := generator_leftDiv_garsideWord n i
          exact LeftDiv.trans (b := lift (garsideWord n)) ⟨lift c, hc.lift_path⟩
            ⟨descendingWord (n + 1), .refl _⟩

/-! ## Simple words -/

/-- A word is simple if it divides the Garside word on the left. -/
def IsSimple (n : Nat) (a : BraidWord n) : Prop :=
  LeftDiv n a (garsideWord n)

/-- A simple word is no longer than the Garside word. -/
theorem IsSimple.length_le {n : Nat} {a : BraidWord n} (h : IsSimple n a) :
    a.length ≤ (garsideWord n).length := by
  obtain ⟨c, hc⟩ := h
  have := hc.preserves_length
  rw [List.length_append] at this
  omega

/-- For two generators, the words equivalent to `σ₀σ₁σ₀` are itself and
`σ₁σ₀σ₁`. -/
theorem eq_of_braidPath_garsideWord_two {w : BraidWord 2}
    (p : BraidPath 2 (garsideWord 2) w) :
    w = [⟨0⟩, ⟨1⟩, ⟨0⟩] ∨ w = [⟨1⟩, ⟨0⟩, ⟨1⟩] := by
  have closed : ∀ {a b : BraidWord 2}, BraidStep 2 a b →
      a = [⟨0⟩, ⟨1⟩, ⟨0⟩] ∨ a = [⟨1⟩, ⟨0⟩, ⟨1⟩] →
      b = [⟨0⟩, ⟨1⟩, ⟨0⟩] ∨ b = [⟨1⟩, ⟨0⟩, ⟨1⟩] := by
    intro a b s ha
    cases s with
    | comm pre suf g h hfar =>
        have := g.idx.isLt
        have := h.idx.isLt
        omega
    | braid pre suf g h hnear =>
        have hlen : (pre ++ [g, h, g] ++ suf).length = 3 := by
          rcases ha with ha | ha <;> rw [ha] <;> rfl
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hpre : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hsuf : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hpre hsuf
        simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at ha ⊢
        rcases ha with ⟨hg, hh, -⟩ | ⟨hg, hh, -⟩
        · exact Or.inr ⟨hh, hg, hh⟩
        · exact Or.inl ⟨hh, hg, hh⟩
  have key : ∀ {a b : BraidWord 2}, BraidPath 2 a b →
      a = [⟨0⟩, ⟨1⟩, ⟨0⟩] ∨ a = [⟨1⟩, ⟨0⟩, ⟨1⟩] →
      b = [⟨0⟩, ⟨1⟩, ⟨0⟩] ∨ b = [⟨1⟩, ⟨0⟩, ⟨1⟩] := by
    intro a b q
    induction q with
    | refl _ => exact id
    | step s _ ih => exact fun ha => ih (closed s ha)
  exact key p (Or.inl (by decide))

/-- Not every word is simple: `σ₀σ₀` does not divide `σ₀σ₁σ₀`. -/
theorem not_isSimple_square : ¬ IsSimple 2 [⟨0⟩, ⟨0⟩] := by
  rintro ⟨c, hc⟩
  rcases eq_of_braidPath_garsideWord_two hc.symm with h | h <;> simp at h

end GarsidesDeep
end Algebra
end Path
end ComputationalPaths
