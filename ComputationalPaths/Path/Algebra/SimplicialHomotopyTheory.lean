/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.Fin.Basic

/-!
# Simplicial Homotopy Theory with Path-valued Kan Conditions

This module formalizes face maps with the simplicial identities, compatible horns
and the Kan condition. The example is the simplicial set whose simplices are the
sequences of points of a type, which is a model of a contractible space.

## Key Results

- `SemisimplicialData`: simplices and face maps with the simplicial identity
- `Horn`: compatible faces, and `Horn.Filled`
- `sequences`: the sequences of points of a type, with the faces that omit an entry
- `sequences_kan`: they have fillers for all horns of dimension at least 2, and the
  filler is unique
- `incompatible_no_filler`: without compatibility there needn't be a filler
- `edge_joins`: any two vertices are joined by an edge
- `diagonal`, `joined_diagonal_iff`: in a discrete space only equal vertices are joined

## References

- Goerss & Jardine, *Simplicial Homotopy Theory*
- May, *Simplicial Objects in Algebraic Topology*
- Quillen, *Homotopical Algebra*
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace SimplicialHomotopyTheory

universe u

/-! ## Face maps -/

/-- Simplices with face maps. -/
structure SemisimplicialData where
  /-- The simplices of each dimension. -/
  simplex : Nat → Type u
  /-- The face opposite to a vertex. -/
  face : ∀ n, Fin (n + 2) → simplex (n + 1) → simplex n
  /-- The simplicial identity `dᵢ dⱼ₊₁ = dⱼ dᵢ` for `i ≤ j`. -/
  face_face : ∀ n (i j : Fin (n + 2)), i ≤ j → ∀ x : simplex (n + 2),
    Path (face n i (face (n + 1) j.succ x)) (face n j (face (n + 1) i.castSucc x))

/-- A horn of dimension `n + 2`: a face for every vertex except `k`, such that two of them agree
where they meet. -/
structure Horn (S : SemisimplicialData.{u}) (n : Nat) (k : Fin (n + 3)) where
  /-- The faces. -/
  faces : ∀ i : Fin (n + 3), i ≠ k → S.simplex (n + 1)
  /-- They agree where they meet. -/
  compatible : ∀ (i j : Fin (n + 2)), i ≤ j → ∀ (hj : j.succ ≠ k) (hi : i.castSucc ≠ k),
    S.face n i (faces j.succ hj) = S.face n j (faces i.castSucc hi)

/-- A filler of a horn: a simplex with the given faces. -/
def Horn.Filled {S : SemisimplicialData.{u}} {n : Nat} {k : Fin (n + 3)} (h : Horn S n k)
    (x : S.simplex (n + 2)) : Prop :=
  ∀ i hi, S.face (n + 1) i x = h.faces i hi

/-- The faces of a simplex without the one opposite to `k` are a horn. -/
def hornOf {S : SemisimplicialData.{u}} {n : Nat} (k : Fin (n + 3)) (x : S.simplex (n + 2)) :
    Horn S n k where
  faces := fun i _ => S.face (n + 1) i x
  compatible := fun i j hij _ _ => (S.face_face n i j hij x).toEq

/-! ## Sequences of points -/

/-- The identity between the maps that omit two values. -/
theorem succAbove_comm {n : Nat} (i j : Fin (n + 2)) (h : i ≤ j) (a : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove a) = i.castSucc.succAbove (j.succAbove a) := by
  have h' : i.val ≤ j.val := h
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] at * <;> omega

/-- The simplices of dimension `n` are the sequences of `n + 1` points, and a face omits one
entry. -/
noncomputable def sequences (X : Type u) : SemisimplicialData.{u} where
  simplex := fun n => Fin (n + 1) → X
  face := fun _ i x a => x (i.succAbove a)
  face_face := fun _ i j h x => Path.stepChain (funext (fun a =>
    _root_.congrArg x (succAbove_comm i j h a)))

/-- In a horn the entry for a vertex doesn't depend on the face. -/
theorem horn_entry {X : Type u} {n : Nat} {k : Fin (n + 3)} (h : Horn (sequences X) n k)
    (i i' : Fin (n + 3)) (hi : i ≠ k) (hi' : i' ≠ k) (a a' : Fin (n + 2))
    (e : i.succAbove a = i'.succAbove a') : h.faces i hi a = h.faces i' hi' a' := by
  have key : ∀ (i i' : Fin (n + 3)) (hi : i ≠ k) (hi' : i' ≠ k) (a a' : Fin (n + 2)),
      i.succAbove a = i'.succAbove a' → i < i' → h.faces i hi a = h.faces i' hi' a' := by
    intro i i' hi hi' a a' e hlt
    have h1 : i ≠ Fin.last (n + 2) := Fin.ne_last_of_lt hlt
    have h2 : i' ≠ 0 := Fin.ne_zero_of_lt hlt
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h2
    obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 h1
    have hmj : m ≤ j := by
      have : m.val < j.val + 1 := hlt
      exact Nat.lt_succ_iff.1 this
    have ha' : a' ≠ m := by
      rintro rfl
      have h3 : j.succ.succAbove a' = a'.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ hlt
      rw [h3] at e
      exact Fin.succAbove_ne _ _ e
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha'
    have h4 : a = j.succAbove b := by
      apply Fin.succAbove_right_injective (p := m.castSucc)
      rw [e, succAbove_comm m j hmj]
    rw [h4]
    exact (congrFun (h.compatible m j hmj hi' hi) b).symm
  rcases lt_trichotomy i i' with hlt | rfl | hlt
  · exact key i i' hi hi' a a' e hlt
  · rw [Fin.succAbove_right_injective e]
  · exact (key i' i hi' hi a' a e.symm hlt).symm

/-- A vertex that is different from `k` and `v`. -/
theorem exists_other {n : Nat} (k v : Fin (n + 3)) : ∃ i, i ≠ k ∧ i ≠ v := by
  by_contra h
  have h1 : ∀ i : Fin (n + 3), i = k ∨ i = v := fun i => by
    by_contra h2
    exact h ⟨i, fun e => h2 (Or.inl e), fun e => h2 (Or.inr e)⟩
  have e0 := h1 ⟨0, by omega⟩
  have e1 := h1 ⟨1, by omega⟩
  have e2 := h1 ⟨2, by omega⟩
  simp only [Fin.ext_iff] at e0 e1 e2
  omega

/-- The Kan condition: every horn of dimension at least 2 has exactly one filler. -/
theorem sequences_kan (X : Type u) (n : Nat) (k : Fin (n + 3)) (h : Horn (sequences X) n k) :
    ∃! x, h.Filled x := by
  have choice : ∀ v : Fin (n + 3), ∃ x : X, ∀ i (hi : i ≠ k) a, i.succAbove a = v →
      h.faces i hi a = x := by
    intro v
    obtain ⟨i, hi, hv⟩ := exists_other k v
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hv.symm
    exact ⟨h.faces i hi a, fun i' hi' a' e => horn_entry h i' i hi' hi a' a (e.trans ha.symm)⟩
  refine ⟨fun v => (choice v).choose, ?_, ?_⟩
  · intro i hi
    funext a
    exact ((choice (i.succAbove a)).choose_spec i hi a rfl).symm
  · intro y hy
    funext v
    obtain ⟨i, hi, hv⟩ := exists_other k v
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hv.symm
    have h1 : y (i.succAbove a) = h.faces i hi a := congrFun (hy i hi) a
    rw [h1]
    exact (choice (i.succAbove a)).choose_spec i hi a rfl

/-- Without compatibility there needn't be a filler: no triangle has the edges `(true, true)`
opposite to the vertex 0 and `(false, false)` opposite to the vertex 2, because they disagree
at the vertex 1. -/
theorem incompatible_no_filler :
    ¬ ∃ x : (sequences Bool).simplex 2,
      (sequences Bool).face 1 0 x = (fun _ => true) ∧
        (sequences Bool).face 1 2 x = (fun _ => false) := by
  rintro ⟨x, h0, h2⟩
  have e0 : x ((0 : Fin 3).succAbove 0) = true := congrFun h0 0
  have e2 : x ((2 : Fin 3).succAbove 1) = false := congrFun h2 1
  have e : (0 : Fin 3).succAbove (0 : Fin 2) = (2 : Fin 3).succAbove (1 : Fin 2) := by decide
  rw [e, e2] at e0
  exact Bool.noConfusion e0

/-! ## Connectedness -/

/-- Two vertices are joined if they are the ends of an edge. -/
def Joined (S : SemisimplicialData.{u}) (a b : S.simplex 0) : Prop :=
  ∃ e : S.simplex 1, S.face 0 1 e = a ∧ S.face 0 0 e = b

/-- In the simplicial set of sequences any two vertices are joined. -/
theorem edge_joins (X : Type u) (a b : (sequences X).simplex 0) : Joined (sequences X) a b := by
  refine ⟨fun i => if i = 0 then a 0 else b 0, ?_, ?_⟩
  · funext i
    obtain rfl := Fin.eq_zero i
    rfl
  · funext i
    obtain rfl := Fin.eq_zero i
    rfl

/-- The constant sequences: the simplicial set of a discrete space. -/
noncomputable def diagonal (X : Type u) : SemisimplicialData.{u} where
  simplex := fun _ => X
  face := fun _ _ x => x
  face_face := fun _ _ _ _ _ => Path.refl _

/-- There two vertices are joined exactly if they are equal. -/
theorem joined_diagonal_iff (X : Type u) (a b : X) : Joined (diagonal X) a b ↔ a = b :=
  ⟨fun ⟨_, h, h'⟩ => h.symm.trans h', fun h => ⟨a, rfl, h⟩⟩

end SimplicialHomotopyTheory
end Algebra
end Path
end ComputationalPaths
