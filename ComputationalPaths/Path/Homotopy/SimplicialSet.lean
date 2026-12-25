/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# Simplicial sets: the simplicial identities and the nerve of a small category

The files on Kan complexes, nerves, quasi-categories and higher topoi share the
definitions of this file, so that the simplicial identities are stated once.

## Key Results

| Definition/Theorem | Statement |
|-------------------|-----------|
| `SSetData` | Simplices with face and degeneracy maps |
| `SimplicialIdentities` | The five simplicial identities |
| `CompositionSystem` | Edges, and the relation "`h` is a composite of `f` and `g`" |
| `CompositionSystem.homotopyCategory` | Edges up to homotopy form a category |
| `SmallCatData` | Small categories |
| `nerve`, `nerve_identities` | The nerve of a small category is a simplicial set |
| `stdSimplex` | The standard simplex, as the nerve of `0 < 1 < ⋯ < n` |
| `stdSimplex_faces_not_commute` | `d₀ d₁` and `d₁ d₀` differ, so the indices matter |

## References

- May, "Simplicial Objects in Algebraic Topology", Section 1
- Goerss & Jardine, "Simplicial Homotopy Theory", Section I.1
- Boardman & Vogt, "Homotopy Invariant Algebraic Structures", for the homotopy category
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy

universe u v

namespace KanComplex

/-! ## Simplicial sets -/

/-- A simplicial set as an indexed family with face and degeneracy maps.  The
    simplicial identities are stated separately, in `SimplicialIdentities`. -/
structure SSetData where
  /-- Simplices in each dimension. -/
  obj : Nat → Type u
  /-- Face maps: d_i : X_{n+1} → X_n. -/
  face : (n : Nat) → Fin (n + 2) → obj (n + 1) → obj n
  /-- Degeneracy maps: s_i : X_n → X_{n+1}. -/
  degen : (n : Nat) → Fin (n + 1) → obj n → obj (n + 1)

/-- The simplicial identities. -/
structure SimplicialIdentities (S : SSetData.{u}) : Prop where
  /-- `d_i d_j = d_{j-1} d_i` for `i < j`. -/
  face_face : ∀ (m : Nat) (i j : Fin (m + 3)) (_h : i.val < j.val) (x : S.obj (m + 2)),
    S.face m ⟨i.val, by omega⟩ (S.face (m + 1) j x) =
      S.face m ⟨j.val - 1, by omega⟩ (S.face (m + 1) i x)
  /-- `d_i s_i = 1`. -/
  face_degen_self : ∀ (n : Nat) (i : Fin (n + 1)) (x : S.obj n),
    S.face n ⟨i.val, by omega⟩ (S.degen n i x) = x
  /-- `d_{i+1} s_i = 1`. -/
  face_degen_succ : ∀ (n : Nat) (i : Fin (n + 1)) (x : S.obj n),
    S.face n ⟨i.val + 1, by omega⟩ (S.degen n i x) = x
  /-- `d_i s_j = s_{j-1} d_i` for `i < j`. -/
  face_degen_lt : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 2)) (h : i.val < j.val)
      (x : S.obj (n + 1)),
    S.face (n + 1) ⟨i.val, by omega⟩ (S.degen (n + 1) j x) =
      S.degen n ⟨j.val - 1, by omega⟩ (S.face n i x)
  /-- `d_i s_j = s_j d_{i-1}` for `i > j + 1`. -/
  face_degen_gt : ∀ (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 1))
      (h : j.val + 1 < i.val) (x : S.obj (n + 1)),
    S.face (n + 1) i (S.degen (n + 1) ⟨j.val, by omega⟩ x) =
      S.degen n j (S.face n ⟨i.val - 1, by omega⟩ x)
  /-- `s_i s_j = s_{j+1} s_i` for `i ≤ j`. -/
  degen_degen : ∀ (n : Nat) (i j : Fin (n + 1)) (_h : i.val ≤ j.val) (x : S.obj n),
    S.degen (n + 1) ⟨i.val, by omega⟩ (S.degen n j x) =
      S.degen (n + 1) ⟨j.val + 1, by omega⟩ (S.degen n i x)

end KanComplex

namespace NerveRealization

open KanComplex

/-! ## Small categories -/

/-- Data for a small category. -/
structure SmallCatData where
  /-- Objects. -/
  Obj : Type u
  /-- Morphisms from a to b. -/
  Hom : Obj → Obj → Type u
  /-- Identity morphism. -/
  id : ∀ a, Hom a a
  /-- Composition. -/
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  /-- Left identity. -/
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  /-- Right identity. -/
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  /-- Associativity. -/
  comp_assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

end NerveRealization

/-! ## Composition up to homotopy

A 2-simplex with edges `f : a → b`, `g : b → c` and `h : a → c` shows `h` as a composite of
`f` and `g`.  In a quasi-category composites exist, and the horns `Λ³₁` and `Λ³₂` give two
rules for four composable vertices.  These rules alone give the homotopy category. -/

/-- Edges with a ternary relation: `IsComp f g h` says that `h` is a composite of `f` and
then `g`. -/
structure CompositionSystem (Obj Edge : Type u) where
  /-- Source. -/
  src : Edge → Obj
  /-- Target. -/
  tgt : Edge → Obj
  /-- Identity edges. -/
  idn : Obj → Edge
  /-- `h` is a composite of `f` and `g`. -/
  IsComp : Edge → Edge → Edge → Prop
  src_idn : ∀ a, src (idn a) = a
  tgt_idn : ∀ a, tgt (idn a) = a
  /-- The ends of a triangle fit. -/
  ends : ∀ {f g h}, IsComp f g h → tgt f = src g ∧ src h = src f ∧ tgt h = tgt g
  /-- Composites exist (the horn `Λ²₁`). -/
  exists_comp : ∀ f g, tgt f = src g → ∃ h, IsComp f g h
  idn_comp : ∀ f, IsComp (idn (src f)) f f
  comp_idn : ∀ f, IsComp f (idn (tgt f)) f
  /-- The horn `Λ³₁`: if `x` is a composite of `f` and `gh`, it is one of `fg` and `h`. -/
  assoc_right : ∀ {f g h fg gh x}, IsComp f g fg → IsComp g h gh → IsComp f gh x →
    IsComp fg h x
  /-- The horn `Λ³₂`: if `x` is a composite of `fg` and `h`, it is one of `f` and `gh`. -/
  assoc_left : ∀ {f g h fg gh x}, IsComp f g fg → IsComp g h gh → IsComp fg h x →
    IsComp f gh x

namespace CompositionSystem

variable {Obj Edge : Type u} (S : CompositionSystem Obj Edge)

/-- Two edges are homotopic if the second is a composite of the first and an identity. -/
def Homotopic (f g : Edge) : Prop := S.IsComp f (S.idn (S.tgt f)) g

variable {S}

theorem Homotopic.src_eq {f g : Edge} (h : S.Homotopic f g) : S.src g = S.src f :=
  (S.ends h).2.1

theorem Homotopic.tgt_eq {f g : Edge} (h : S.Homotopic f g) : S.tgt g = S.tgt f :=
  (S.ends h).2.2.trans (S.tgt_idn _)

theorem Homotopic.refl (f : Edge) : S.Homotopic f f := S.comp_idn f

/-- The composite of an identity with itself is that identity. -/
theorem idn_idn (a : Obj) : S.IsComp (S.idn a) (S.idn a) (S.idn a) := by
  have h := S.comp_idn (S.idn a)
  rwa [S.tgt_idn] at h

theorem Homotopic.symm {f g : Edge} (h : S.Homotopic f g) : S.Homotopic g f := by
  unfold Homotopic
  rw [h.tgt_eq]
  exact S.assoc_right h (idn_idn _) (S.comp_idn f)

theorem Homotopic.trans {f g h : Edge} (h₁ : S.Homotopic f g) (h₂ : S.Homotopic g h) :
    S.Homotopic f h := by
  unfold Homotopic at h₂
  rw [h₁.tgt_eq] at h₂
  exact S.assoc_left h₁ (idn_idn _) h₂

/-- Composites are unique up to homotopy. -/
theorem IsComp.unique {f g h h' : Edge} (H : S.IsComp f g h) (H' : S.IsComp f g h') :
    S.Homotopic h h' := by
  unfold Homotopic
  rw [(S.ends H).2.2]
  exact S.assoc_right H (S.comp_idn g) H'

theorem IsComp.congr_right {f g h h' : Edge} (H : S.IsComp f g h) (hh : S.Homotopic h h') :
    S.IsComp f g h' := by
  unfold Homotopic at hh
  rw [(S.ends H).2.2] at hh
  exact S.assoc_left H (S.comp_idn g) hh

theorem IsComp.congr_snd {f g g' h : Edge} (H : S.IsComp f g h) (hg : S.Homotopic g g') :
    S.IsComp f g' h :=
  S.assoc_left H hg (by rw [← (S.ends H).2.2]; exact S.comp_idn h)

theorem IsComp.congr_fst {f f' g h : Edge} (H : S.IsComp f g h) (hf : S.Homotopic f f') :
    S.IsComp f' g h :=
  S.assoc_right hf (by rw [(S.ends H).1]; exact S.idn_comp g) H

variable (S)

/-- Edges from `a` to `b`. -/
def Hom (a b : Obj) : Type u := {f : Edge // S.src f = a ∧ S.tgt f = b}

/-- Homotopy as an equivalence relation on the edges from `a` to `b`. -/
def homSetoid (a b : Obj) : Setoid (S.Hom a b) where
  r := fun f g => S.Homotopic f.1 g.1
  iseqv := ⟨fun f => .refl f.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Morphisms of the homotopy category: edges up to homotopy. -/
def HoHom (a b : Obj) : Type u := Quotient (S.homSetoid a b)

variable {S}

/-- The class of an edge. -/
def cls {a b : Obj} (f : S.Hom a b) : S.HoHom a b := Quotient.mk _ f

/-- Two edges have the same class exactly when they are homotopic. -/
theorem cls_eq_iff {a b : Obj} (f g : S.Hom a b) : cls f = cls g ↔ S.Homotopic f.1 g.1 :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- A chosen composite. -/
noncomputable def chosenComp {a b c : Obj} (f : S.Hom a b) (g : S.Hom b c) : S.Hom a c :=
  let e := S.exists_comp f.1 g.1 (f.2.2.trans g.2.1.symm)
  ⟨e.choose, (S.ends e.choose_spec).2.1.trans f.2.1, (S.ends e.choose_spec).2.2.trans g.2.2⟩

theorem chosenComp_spec {a b c : Obj} (f : S.Hom a b) (g : S.Hom b c) :
    S.IsComp f.1 g.1 (chosenComp f g).1 :=
  (S.exists_comp f.1 g.1 (f.2.2.trans g.2.1.symm)).choose_spec

/-- Composition of classes. -/
noncomputable def hoComp {a b c : Obj} : S.HoHom a b → S.HoHom b c → S.HoHom a c :=
  Quotient.lift₂ (fun f g => cls (chosenComp f g)) (fun f g f' g' hf hg =>
    (cls_eq_iff _ _).2 (IsComp.unique
      (((chosenComp_spec f g).congr_fst hf).congr_snd hg) (chosenComp_spec f' g')))

/-- The class of any composite is the composite of the classes. -/
theorem cls_of_isComp {a b c : Obj} {f : S.Hom a b} {g : S.Hom b c} {h : S.Hom a c}
    (H : S.IsComp f.1 g.1 h.1) : cls h = hoComp (cls f) (cls g) :=
  (cls_eq_iff _ _).2 (H.unique (chosenComp_spec f g))

variable (S)

/-- The identity edge of `a`, as an edge from `a` to `a`. -/
def idnHom (a : Obj) : S.Hom a a := ⟨S.idn a, S.src_idn a, S.tgt_idn a⟩

/-- The homotopy category (Boardman and Vogt): objects are the vertices, morphisms are edges
up to homotopy. -/
noncomputable def homotopyCategory : NerveRealization.SmallCatData.{u} where
  Obj := Obj
  Hom := S.HoHom
  id := fun a => cls (S.idnHom a)
  comp := hoComp
  id_comp := fun {a b} f => by
    induction f using Quotient.ind with
    | _ f =>
      refine (cls_of_isComp (h := f) ?_).symm
      have h := S.idn_comp f.1
      rwa [f.2.1] at h
  comp_id := fun {a b} f => by
    induction f using Quotient.ind with
    | _ f =>
      refine (cls_of_isComp (h := f) ?_).symm
      have h := S.comp_idn f.1
      rwa [f.2.2] at h
  comp_assoc := fun {a b c d} f g h => by
    induction f using Quotient.ind with
    | _ f =>
    induction g using Quotient.ind with
    | _ g =>
    induction h using Quotient.ind with
    | _ h =>
      exact (cls_eq_iff _ _).2 (IsComp.unique
        (S.assoc_left (chosenComp_spec f g) (chosenComp_spec g h)
          (chosenComp_spec (chosenComp f g) h))
        (chosenComp_spec f (chosenComp g h)))

end CompositionSystem

/-! ## The nerve of a small category -/

namespace NerveRealization

open KanComplex

namespace SmallCatData

variable (C : SmallCatData.{u})

/-- Chains of `n` morphisms, each starting where the one before ends, with first object
`a`. -/
def Chain : Nat → C.Obj → Type u
  | 0, _ => PUnit
  | n + 1, a => Σ b, C.Hom a b × Chain n b

/-- Leave out the vertex `i + 1` of a chain: compose the two morphisms that meet there, or
drop the last morphism if it is the last vertex. -/
def dropVertexSucc : (n : Nat) → Nat → (a : C.Obj) → C.Chain (n + 1) a → C.Chain n a
  | 0, _, _, _ => ⟨⟩
  | _ + 1, 0, _, ⟨_, f, c, g, r⟩ => ⟨c, C.comp f g, r⟩
  | n + 1, i + 1, _, ⟨b, f, r⟩ => ⟨b, f, dropVertexSucc n i b r⟩

/-- Repeat the vertex `i` of a chain by inserting its identity. -/
def insertId : (i n : Nat) → (a : C.Obj) → C.Chain n a → C.Chain (n + 1) a
  | 0, _, a, r => ⟨a, C.id a, r⟩
  | _ + 1, 0, a, r => ⟨a, C.id a, r⟩
  | i + 1, n + 1, _, ⟨b, f, r⟩ => ⟨b, f, insertId i n b r⟩

variable {C}

theorem drop_drop : (n i j : Nat) → i ≤ j → (a : C.Obj) → (r : C.Chain (n + 2) a) →
    C.dropVertexSucc n i a (C.dropVertexSucc (n + 1) (j + 1) a r) =
      C.dropVertexSucc n j a (C.dropVertexSucc (n + 1) i a r)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, 0, 0, _, _, ⟨_, f, _, g, d, h, s⟩ => by
      show (⟨d, C.comp f (C.comp g h), s⟩ : Σ b, C.Hom _ b × C.Chain _ b) =
        ⟨d, C.comp (C.comp f g) h, s⟩
      rw [C.comp_assoc]
  | _ + 1, 0, _ + 1, _, _, ⟨_, _, _, _, _⟩ => rfl
  | n + 1, i + 1, j + 1, h, _, ⟨b, f, r⟩ =>
      _root_.congrArg (fun s => (⟨b, f, s⟩ : C.Chain (n + 1) _))
        (drop_drop n i j (Nat.le_of_succ_le_succ h) b r)

theorem insert_insert : (n i j : Nat) → i ≤ j → j ≤ n → (a : C.Obj) → (r : C.Chain n a) →
    C.insertId i (n + 1) a (C.insertId j n a r) =
      C.insertId (j + 1) (n + 1) a (C.insertId i n a r)
  | _, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, j + 1, _, h, _, _ => absurd h (Nat.not_succ_le_zero j)
  | n + 1, i + 1, j + 1, h, h', _, ⟨b, f, r⟩ =>
      _root_.congrArg (fun s => (⟨b, f, s⟩ : C.Chain (n + 3) _))
        (insert_insert n i j (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ h') b r)

/-- Leaving out the second copy of a repeated vertex. -/
theorem drop_insert_self : (n i : Nat) → i ≤ n → (a : C.Obj) → (r : C.Chain n a) →
    C.dropVertexSucc n i a (C.insertId i n a r) = r
  | 0, _, _, _, _ => rfl
  | n + 1, 0, _, _, ⟨b, f, r⟩ => by
      show (⟨b, C.comp (C.id _) f, r⟩ : C.Chain (n + 1) _) = ⟨b, f, r⟩
      rw [C.id_comp]
  | n + 1, i + 1, h, _, ⟨b, f, r⟩ =>
      _root_.congrArg (fun s => (⟨b, f, s⟩ : C.Chain (n + 1) _))
        (drop_insert_self n i (Nat.le_of_succ_le_succ h) b r)

/-- Leaving out the first copy of a repeated vertex. -/
theorem drop_insert_succ : (n i : Nat) → i < n → (a : C.Obj) → (r : C.Chain n a) →
    C.dropVertexSucc n i a (C.insertId (i + 1) n a r) = r
  | n + 1, 0, _, _, ⟨b, f, r⟩ => by
      show (⟨b, C.comp f (C.id b), r⟩ : C.Chain (n + 1) _) = ⟨b, f, r⟩
      rw [C.comp_id]
  | n + 1, i + 1, h, _, ⟨b, f, r⟩ =>
      _root_.congrArg (fun s => (⟨b, f, s⟩ : C.Chain (n + 1) _))
        (drop_insert_succ n i (Nat.lt_of_succ_lt_succ h) b r)

theorem drop_insert_lt : (n i j : Nat) → i < j → j ≤ n → (a : C.Obj) →
    (r : C.Chain (n + 1) a) →
    C.dropVertexSucc (n + 1) i a (C.insertId (j + 1) (n + 1) a r) =
      C.insertId j n a (C.dropVertexSucc n i a r)
  | 0, _, 0, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | 0, _, j + 1, _, h, _, _ => absurd h (Nat.not_succ_le_zero j)
  | _ + 1, 0, _ + 1, _, _, _, ⟨_, _, _, _, _⟩ => rfl
  | n + 1, i + 1, j + 1, h, h', _, ⟨b, f, r⟩ =>
      _root_.congrArg (fun s => (⟨b, f, s⟩ : C.Chain (n + 2) _))
        (drop_insert_lt n i j (Nat.lt_of_succ_lt_succ h) (Nat.le_of_succ_le_succ h') b r)

theorem drop_insert_gt : (n i j : Nat) → j ≤ i → i ≤ n → (a : C.Obj) →
    (r : C.Chain (n + 1) a) →
    C.dropVertexSucc (n + 1) (i + 1) a (C.insertId j (n + 1) a r) =
      C.insertId j n a (C.dropVertexSucc n i a r)
  | _, _, 0, _, _, _, _ => rfl
  | 0, i + 1, _ + 1, _, h, _, _ => absurd h (Nat.not_succ_le_zero i)
  | n + 1, i + 1, j + 1, h, h', _, ⟨b, f, r⟩ =>
      _root_.congrArg (fun s => (⟨b, f, s⟩ : C.Chain (n + 2) _))
        (drop_insert_gt n i j (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ h') b r)

variable (C)

/-- The face `d_i` of the nerve.  Vertex 0 is left out by dropping the first morphism. -/
def nerveFace (n : Nat) : Nat → (Σ a, C.Chain (n + 1) a) → Σ a, C.Chain n a
  | 0, ⟨_, b, _, r⟩ => ⟨b, r⟩
  | i + 1, ⟨a, r⟩ => ⟨a, C.dropVertexSucc n i a r⟩

/-- The degeneracy `s_i` of the nerve. -/
def nerveDegen (n i : Nat) (x : Σ a, C.Chain n a) : Σ a, C.Chain (n + 1) a :=
  ⟨x.1, C.insertId i n x.1 x.2⟩

end SmallCatData

/-- The nerve of a small category: an `n`-simplex is a chain of `n` composable morphisms. -/
def nerve (C : SmallCatData.{u}) : SSetData.{u} where
  obj := fun n => Σ a, C.Chain n a
  face := fun n i x => C.nerveFace n i.val x
  degen := fun n i x => C.nerveDegen n i.val x

open SmallCatData in
/-- The nerve of a small category satisfies the simplicial identities. -/
theorem nerve_identities (C : SmallCatData.{u}) : SimplicialIdentities (nerve C) where
  face_face := fun m ⟨i, hi⟩ ⟨j, hj⟩ h x => by
    change i < j at h
    show C.nerveFace m i (C.nerveFace (m + 1) j x) =
      C.nerveFace m (j - 1) (C.nerveFace (m + 1) i x)
    match i, j, h, x with
    | 0, 1, _, ⟨_, _, _, _, _, _⟩ => rfl
    | 0, _ + 2, _, ⟨_, _, _, _⟩ => rfl
    | i + 1, j + 2, h, ⟨a, r⟩ =>
        exact _root_.congrArg (Sigma.mk a) (drop_drop m i j (by omega) a r)
  face_degen_self := fun n ⟨i, hi⟩ x => by
    show C.nerveFace n i (C.nerveDegen n i x) = x
    match i, hi, x with
    | 0, _, ⟨_, _⟩ => rfl
    | i + 1, hi, ⟨a, r⟩ =>
        exact _root_.congrArg (Sigma.mk a) (drop_insert_succ n i (by omega) a r)
  face_degen_succ := fun n ⟨i, hi⟩ ⟨a, r⟩ =>
    _root_.congrArg (Sigma.mk a) (drop_insert_self n i (by omega) a r)
  face_degen_lt := fun n ⟨i, hi⟩ ⟨j, hj⟩ h x => by
    change i < j at h
    show C.nerveFace (n + 1) i (C.nerveDegen (n + 1) j x) =
      C.nerveDegen n (j - 1) (C.nerveFace n i x)
    match i, j, h, hj, x with
    | 0, _ + 1, _, _, ⟨_, _, _, _⟩ => rfl
    | i + 1, j + 2, h, hj, ⟨a, r⟩ =>
        exact _root_.congrArg (Sigma.mk a)
          (drop_insert_lt n i (j + 1) (by omega) (by omega) a r)
  face_degen_gt := fun n ⟨i, hi⟩ ⟨j, hj⟩ h x => by
    change j + 1 < i at h
    show C.nerveFace (n + 1) i (C.nerveDegen (n + 1) j x) =
      C.nerveDegen n j (C.nerveFace n (i - 1) x)
    match i, h, hi, x with
    | i + 2, h, hi, ⟨a, r⟩ =>
        exact _root_.congrArg (Sigma.mk a)
          (drop_insert_gt n i j (by omega) (by omega) a r)
  degen_degen := fun n ⟨i, hi⟩ ⟨j, hj⟩ h ⟨a, r⟩ =>
    _root_.congrArg (Sigma.mk a) (insert_insert n i j h (by omega) a r)

/-! ## Standard simplices -/

/-- The ordered set `0 < 1 < ⋯ < n` as a category. -/
def ordinal (n : Nat) : SmallCatData.{0} where
  Obj := Fin (n + 1)
  Hom := fun a b => PLift (a ≤ b)
  id := fun a => ⟨Nat.le_refl a.val⟩
  comp := fun f g => ⟨Nat.le_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The standard simplex `Δⁿ`. -/
def stdSimplex (n : Nat) : SSetData.{0} := nerve (ordinal n)

/-- It satisfies the simplicial identities. -/
theorem stdSimplex_identities (n : Nat) : SimplicialIdentities (stdSimplex n) :=
  nerve_identities _

/-- The 2-simplex `0 < 1 < 2` of `Δ²`. -/
def topTriangle : (stdSimplex 2).obj 2 :=
  ⟨(0 : Fin 3), (1 : Fin 3), ⟨by decide⟩, (2 : Fin 3), ⟨by decide⟩, ⟨⟩⟩

/-- Faces don't commute as they stand: `d₀ d₁` of the triangle is the vertex 2, and `d₁ d₀`
is the vertex 1.  The identity is `d₀ d₁ = d₀ d₀`. -/
theorem stdSimplex_faces_not_commute :
    (stdSimplex 2).face 0 ⟨0, by decide⟩ ((stdSimplex 2).face 1 ⟨1, by decide⟩ topTriangle) ≠
      (stdSimplex 2).face 0 ⟨1, by decide⟩
        ((stdSimplex 2).face 1 ⟨0, by decide⟩ topTriangle) := by
  intro h
  have h' : (2 : Fin 3) = 1 := _root_.congrArg (fun x : Σ a, (ordinal 2).Chain 0 a => x.1) h
  exact absurd h' (by decide)

/-- The two orders of leaving out vertices 0 and 1 of the triangle, as a path. -/
noncomputable def topTriangle_face_path :
    Path ((stdSimplex 2).face 0 ⟨0, by decide⟩
        ((stdSimplex 2).face 1 ⟨1, by decide⟩ topTriangle))
      ((stdSimplex 2).face 0 ⟨0, by decide⟩
        ((stdSimplex 2).face 1 ⟨0, by decide⟩ topTriangle)) :=
  Path.stepChain
    ((stdSimplex_identities 2).face_face 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) _)

end NerveRealization

end Homotopy
end Path
end ComputationalPaths
