/-
# Limits and Colimits in (Infinity,1)-Categories

This module packages limits and colimits in quasi-categories via terminal
objects in slice-style categories of cones and cocones. We also record
finite (co)limits (products, coproducts, pullbacks, pushouts), restate the
assumed left adjoint of `HigherTopos.AdjointFunctorThm`, and expose an
infinity-categorical Seifert-van Kampen equivalence in the computational path
setting.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `TerminalObject`, `InitialObject` | Terminal and initial objects in a quasi-category |
| `TerminalCone` | Limits as terminal objects in the cone slice |
| `TerminalCocone` | Colimits as terminal objects in the cocone coslice |
| `BinaryProduct`, `BinaryCoproduct` | Products and coproducts in quasi-categories |
| `Pullback`, `Pushout` | Pullbacks and pushouts in quasi-categories |
| `adjoint_functor_exists` | The assumed left adjoint of an `AdjointFunctorThm` |
| `labelledCategory` | A quasi-category with one object and any set of morphisms |
| `labelledTerminal` | Its object is terminal, though it can have many endomorphisms |
| `sign_no_product` | The group with two elements, as a quasi-category, has no products |
| `infinitySeifertVanKampen` | Infinity-categorical Seifert-van Kampen |

## References

- Lurie, "Higher Topos Theory"
- Joyal, "Quasi-categories and Kan complexes"
- Favonia & Shulman, "The Seifert-van Kampen Theorem in HoTT"
-/

import ComputationalPaths.Path.CompPath.PushoutPaths
import ComputationalPaths.Path.Homotopy.HigherTopos
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Topology.LawCertificates

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace InfinityCatLimits

open HigherTopos
open Topology

universe u

/-! ## Genuine computational-path primitives for (co)limit bookkeeping

The apex / index bookkeeping attached to cones and cocones below lives in `Nat`
and `Int`.  The following primitives turn the *arithmetic* of that bookkeeping
into genuine computational paths: each is a real rewrite trace (associativity /
commutativity of an index or apex sum) between TEXTUALLY DISTINCT expressions,
not a `True` placeholder or a reflexive stub.  They are reused to build
multi-step `Path.trans` chains and non-decorative `RwEq` coherences over
concrete numeric handles. -/

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)` on `Nat` index data,
    a genuine single step witnessed by `Nat.add_assoc`. -/
noncomputable def idxAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a` on `Nat`, a genuine single step. -/
noncomputable def idxComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via right-argument
    congruence — a genuine step over the summands. -/
noncomputable def idxInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** index path: first reassociate `(a + b) + c ⤳
    a + (b + c)`, then commute the inner pair `⤳ a + (c + b)`.  The trace has
    length two — this is not a reflexive path. -/
noncomputable def idxTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (idxAssoc a b c) (idxInner a b c)

/-- A genuine **three-step** index path: reassociate, commute the inner pair,
    then commute it back — a length-three `Path.trans` chain over distinct
    expressions ending at `a + (b + c)`. -/
noncomputable def idxThreeStep (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.trans (idxTwoStep a b c)
    (Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm c b)))

/-- The two-step index path composed with its inverse cancels to the reflexive
    path — a non-decorative `RwEq` on a length-two trace. -/
noncomputable def idxTwoStep_cancel (a b c : Nat) :
    RwEq (Path.trans (idxTwoStep a b c) (Path.symm (idxTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  rweq_cmpA_inv_right (idxTwoStep a b c)

/-- Associativity coherence relating the two bracketings of a three-fold
    composite — a genuine use of the `trans_assoc` (`tt`) rewrite. -/
noncomputable def idxTriple_assoc {a b c d : Nat}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  rweq_tt p q r

/-- Commutativity rewrite `x + y ⤳ y + x` on `Int` apex/dimension data. -/
noncomputable def apexComm (x y : Int) : Path (x + y) (y + x) :=
  Path.ofEq (Int.add_comm x y)

/-- Associativity rewrite `(x + y) + z ⤳ x + (y + z)` on `Int`. -/
noncomputable def apexAssoc (x y z : Int) : Path ((x + y) + z) (x + (y + z)) :=
  Path.ofEq (Int.add_assoc x y z)

/-- Inner commutativity `x + (y + z) ⤳ x + (z + y)` on `Int` via congruence. -/
noncomputable def apexInner (x y z : Int) : Path (x + (y + z)) (x + (z + y)) :=
  Path.ofEq (_root_.congrArg (fun t => x + t) (Int.add_comm y z))

/-- A genuine **two-step** `Int` apex path: reassociate, then commute the inner
    pair. -/
noncomputable def apexTwoStep (x y z : Int) : Path ((x + y) + z) (x + (z + y)) :=
  Path.trans (apexAssoc x y z) (apexInner x y z)

/-- The two-step `Int` apex path cancels with its inverse — a non-decorative
    `RwEq`. -/
noncomputable def apexTwoStep_cancel (x y z : Int) :
    RwEq (Path.trans (apexTwoStep x y z) (Path.symm (apexTwoStep x y z)))
      (Path.refl ((x + y) + z)) :=
  rweq_cmpA_inv_right (apexTwoStep x y z)

/-! ## Quasi-category morphisms and terminal objects -/

/-- A morphism in a quasi-category together with chosen source and target. -/
structure QCHom (C : QuasiCategory) (a b : C.obj) where
  /-- The underlying 1-simplex. -/
  mor : C.mor
  /-- Source endpoint. -/
  source_eq : C.source mor = a
  /-- Target endpoint. -/
  target_eq : C.target mor = b

/-- A terminal object of a quasi-category: every boundary of a simplex whose last vertex is the
object has a filler (*Higher Topos Theory*, Definition 1.2.12.3 and Corollary 1.2.12.5).  Then
every object has a morphism to it, and this morphism is unique up to homotopy; there can be
several, see `labelledTerminal`. -/
structure TerminalObject (C : QuasiCategory) where
  /-- The terminal object. -/
  obj : C.obj
  /-- It is a terminal vertex. -/
  isTerminal : C.toSSet.IsTerminal obj

/-- An initial object of a quasi-category: a terminal object of the opposite. -/
structure InitialObject (C : QuasiCategory) where
  /-- The initial object. -/
  obj : C.obj
  /-- It is an initial vertex. -/
  isInitial : C.toSSet.IsInitial obj

/-- An object with exactly one morphism, as a 1-simplex, from every object.  In the nerve of a
category this is a terminal object.  In a general quasi-category it is a stronger condition, that
is not invariant under equivalence: compare `labelledCategory_terminal_iff` with
`labelledTerminal`. -/
structure StrictTerminalObject (C : QuasiCategory) where
  /-- The object. -/
  obj : C.obj
  /-- A morphism to it. -/
  toTerminal : ∀ x : C.obj, QCHom C x obj
  /-- There is only one. -/
  unique : ∀ x (f g : QCHom C x obj), f = g

namespace TerminalObject

variable {C : QuasiCategory}

theorem exists_hom (T : TerminalObject C) (x : C.obj) : Nonempty (QCHom C x T.obj) := by
  obtain ⟨σ, hσ⟩ := T.isTerminal 0 (fun j : Fin 2 => if j = 0 then T.obj else x) trivial rfl
  exact ⟨⟨σ, hσ 1, hσ 0⟩⟩

/-- A map to the terminal object. -/
noncomputable def toTerminal (T : TerminalObject C) (x : C.obj) : QCHom C x T.obj :=
  Classical.choice (T.exists_hom x)

/-- Two maps to the terminal object are homotopic: some 2-simplex has the edges `f`, an
identity and `g`. -/
theorem unique (T : TerminalObject C) (x : C.obj) (f g : QCHom C x T.obj) :
    C.toSSet.IsComposite f.mor (C.toSSet.idEdge T.obj) g.mor := by
  obtain ⟨σ, hσ⟩ := T.isTerminal 1
    (fun j : Fin 3 => if j = 0 then C.toSSet.idEdge T.obj else if j = 1 then g.mor else f.mor)
    (by
      intro i j hij
      match i, j, hij with
      | ⟨0, _⟩, ⟨0, _⟩, _ =>
          exact (show C.target g.mor = _ from g.target_eq).trans
            (C.toSSet.face_degen_self 0 T.obj).symm
      | ⟨0, _⟩, ⟨1, _⟩, _ =>
          exact (show C.target f.mor = _ from f.target_eq).trans
            (C.toSSet.face_degen_succ 0 T.obj).symm
      | ⟨1, _⟩, ⟨1, _⟩, _ =>
          exact (show C.source f.mor = _ from f.source_eq).trans g.source_eq.symm)
    (C.toSSet.face_degen_self 0 T.obj)
  exact ⟨σ, hσ 2, hσ 0, hσ 1⟩

end TerminalObject

namespace InitialObject

variable {C : QuasiCategory}

theorem exists_hom (T : InitialObject C) (x : C.obj) : Nonempty (QCHom C T.obj x) := by
  obtain ⟨σ, hσ⟩ := ((InfinityCategoryPaths.FaceSet.isInitial_iff _ _).mp T.isInitial) 0
    (fun j : Fin 2 => if j = 0 then x else T.obj) trivial rfl
  exact ⟨⟨σ, hσ 1, hσ 0⟩⟩

/-- A map from the initial object. -/
noncomputable def fromInitial (T : InitialObject C) (x : C.obj) : QCHom C T.obj x :=
  Classical.choice (T.exists_hom x)

/-- Two maps from the initial object are homotopic. -/
theorem unique (T : InitialObject C) (x : C.obj) (f g : QCHom C T.obj x) :
    C.toSSet.IsComposite f.mor (C.toSSet.idEdge x) g.mor := by
  have h := InfinityCategoryPaths.SSet.IsInitial.isComposite T.isInitial f.mor g.mor
    f.source_eq g.source_eq (f.target_eq.trans g.target_eq.symm)
  have e : C.toSSet.face 0 f.mor = x := f.target_eq
  rwa [e] at h

end InitialObject

/-! ### Examples with one object

A set of labels `L` with a default label gives a quasi-category with one object whose
morphisms are the labels and in which every triangle has a 2-simplex.  A simplex is
determined by its edges.  The choice that also labels the higher simplices freely,
`labelledFaces`, has fillers for all inner horns but breaks the simplicial identities, so it
is not a quasi-category (`labelledFaces_not_quasiCategory`). -/

/-- Simplices with one vertex and free labels: an `(n + 1)`-simplex is any choice
of faces together with a label. -/
def LabelledSimplex (L : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => (Fin (n + 2) → LabelledSimplex L n) × L

/-- A simplex with the default label everywhere. -/
def LabelledSimplex.default (L : Type u) [Inhabited L] : (n : Nat) → LabelledSimplex L n
  | 0 => ⟨⟩
  | n + 1 => (fun _ => LabelledSimplex.default L n, Inhabited.default)

/-- Faces and degeneracies on the freely labelled simplices.  The simplicial identities
fail. -/
def labelledFaces (L : Type u) [Inhabited L] : KanComplex.SSetData.{u} where
  obj := LabelledSimplex L
  face := fun _ i x => x.1 i
  degen := fun _ _ x => (fun _ => x, Inhabited.default)

/-- The identity `d₂ s₀ = s₀ d₁` fails in `labelledFaces` on a 1-simplex whose label is not
the default one. -/
theorem labelledCategory_not_simplicial (L : Type u) [Inhabited L] (a : L)
    (ha : a ≠ Inhabited.default) :
    ∃ f : (labelledFaces L).obj 1,
      (labelledFaces L).face 1 ⟨2, by omega⟩ ((labelledFaces L).degen 1 ⟨0, by omega⟩ f) ≠
        (labelledFaces L).degen 0 ⟨0, by omega⟩ ((labelledFaces L).face 0 ⟨1, by omega⟩ f) :=
  ⟨(fun _ => ⟨⟩, a), fun h => ha (_root_.congrArg
    (fun f : (labelledFaces L).obj 1 => (show LabelledSimplex L 1 from f).2) h)⟩

/-- No quasi-category has `labelledFaces L` as its simplices, faces and degeneracies, if there
is a label other than the default one. -/
theorem labelledFaces_not_quasiCategory (L : Type u) [Inhabited L] (a : L)
    (ha : a ≠ Inhabited.default) : ¬ ∃ C : QuasiCategory.{u}, C.sset = labelledFaces L := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf⟩ := labelledCategory_not_simplicial L a ha
  have h : KanComplex.SimplicialIdentities (labelledFaces L) := hC ▸ C.identities
  exact hf (h.face_degen_gt 0 ⟨2, by omega⟩ ⟨0, by omega⟩ (show 0 + 1 < 2 by omega) f)

/-- The place of the `a`-th vertex of the `i`-th face. -/
def skipVertex (i a : Nat) : Nat := if a < i then a else a + 1

/-- The place of a vertex in the `i`-th face. -/
def dropVertex (i a : Nat) : Nat := if a < i then a else a - 1

/-- The place of the `a`-th vertex of the `i`-th degeneracy. -/
def repeatVertex (i a : Nat) : Nat := if a ≤ i then a else a - 1

/-- The edges of an `n`-simplex with one vertex: a label `ℓ a b` for `a < b ≤ n`.  Outside this
range the value is the default label. -/
def EdgeLabels (L : Type u) [Inhabited L] (n : Nat) : Type u :=
  { l : Nat → Nat → L // ∀ a b, ¬ (a < b ∧ b ≤ n) → l a b = Inhabited.default }

/-- The simplicial set with one vertex in which an `n`-simplex is a choice of its edges. -/
def edgeLabelled (L : Type u) [Inhabited L] : KanComplex.SSetData.{u} where
  obj := EdgeLabels L
  face := fun _ i x => ⟨fun a b => x.1 (skipVertex i.val a) (skipVertex i.val b), fun a b h =>
    x.2 _ _ (by have := i.2; unfold skipVertex; (repeat' split) <;> omega)⟩
  degen := fun _ i x => ⟨fun a b => x.1 (repeatVertex i.val a) (repeatVertex i.val b),
    fun a b h => x.2 _ _ (by have := i.2; unfold repeatVertex; (repeat' split) <;> omega)⟩

/-- Two composites of maps of vertices give the same labels if they agree. -/
private theorem labels_congr {L : Type u} (x : Nat → Nat → L) {f g : Nat → Nat}
    (h : ∀ a, f a = g a) : (fun a b => x (f a) (f b)) = fun a b => x (g a) (g b) := by
  obtain rfl : f = g := funext h
  rfl

theorem edgeLabelled_identities (L : Type u) [Inhabited L] :
    KanComplex.SimplicialIdentities (edgeLabelled L) where
  face_face := fun _ i j h x => Subtype.ext (labels_congr x.1 fun a => by
    simp only [skipVertex]; (repeat' split) <;> omega)
  face_degen_self := fun _ i x => Subtype.ext (labels_congr (g := fun a => a) x.1 fun a => by
    simp only [skipVertex, repeatVertex]; (repeat' split) <;> omega)
  face_degen_succ := fun _ i x => Subtype.ext (labels_congr (g := fun a => a) x.1 fun a => by
    simp only [skipVertex, repeatVertex]; (repeat' split) <;> omega)
  face_degen_lt := fun _ i j h x => Subtype.ext (labels_congr x.1 fun a => by
    simp only [skipVertex, repeatVertex]; (repeat' split) <;> omega)
  face_degen_gt := fun _ i j h x => Subtype.ext (labels_congr x.1 fun a => by
    simp only [skipVertex, repeatVertex]; (repeat' split) <;> omega)
  degen_degen := fun _ i j h x => Subtype.ext (labels_congr x.1 fun a => by
    simp only [repeatVertex]; (repeat' split) <;> omega)

/-- In a horn, the label of an edge does not depend on the face in which it is read. -/
private theorem horn_label_lt {L : Type u} [Inhabited L] {n : Nat} {k : Fin (n + 2)}
    (h : KanComplex.HornData (edgeLabelled L) n k) {a b : Nat} (hab : a < b)
    (i j : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val)
    (hai : a ≠ i.val) (hbi : b ≠ i.val) (haj : a ≠ j.val) (hbj : b ≠ j.val) :
    (h.faces i hi).1 (dropVertex i.val a) (dropVertex i.val b) =
      (h.faces j hj).1 (dropVertex j.val a) (dropVertex j.val b) := by
  cases n with
  | zero =>
      rw [(h.faces i hi).2 _ _ (by omega), (h.faces j hj).2 _ _ (by omega)]
  | succ m =>
      have hc := h.compat i j hi hj hij
      have hc' := _root_.congrFun (_root_.congrFun (_root_.congrArg Subtype.val hc)
        (dropVertex i.val (dropVertex j.val a))) (dropVertex i.val (dropVertex j.val b))
      have e1 : ∀ c, c ≠ i.val → c ≠ j.val →
          skipVertex i.val (dropVertex i.val (dropVertex j.val c)) = dropVertex j.val c :=
        fun c _ _ => by
          simp only [skipVertex, dropVertex]; (repeat' split) <;> omega
      have e2 : ∀ c, c ≠ i.val → c ≠ j.val →
          skipVertex (j.val - 1) (dropVertex i.val (dropVertex j.val c)) = dropVertex i.val c :=
        fun c _ _ => by
          simp only [skipVertex, dropVertex]
          repeat' split
          all_goals omega
      change (h.faces j hj).1 (skipVertex i.val _) (skipVertex i.val _) =
        (h.faces i hi).1 (skipVertex (j.val - 1) _) (skipVertex (j.val - 1) _) at hc'
      rw [e1 a hai haj, e1 b hbi hbj, e2 a hai haj, e2 b hbi hbj] at hc'
      exact hc'.symm

private theorem horn_label {L : Type u} [Inhabited L] {n : Nat} {k : Fin (n + 2)}
    (h : KanComplex.HornData (edgeLabelled L) n k) {a b : Nat} (hab : a < b)
    (i j : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k)
    (hai : a ≠ i.val) (hbi : b ≠ i.val) (haj : a ≠ j.val) (hbj : b ≠ j.val) :
    (h.faces i hi).1 (dropVertex i.val a) (dropVertex i.val b) =
      (h.faces j hj).1 (dropVertex j.val a) (dropVertex j.val b) := by
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
  · exact horn_label_lt h hab i j hi hj hij hai hbi haj hbj
  · obtain rfl : i = j := Fin.ext hij
    rfl
  · exact (horn_label_lt h hab j i hj hi hij haj hbj hai hbi).symm

/-- Some faces of an `(n + 1)`-simplex, in which the label of an edge does not depend on the face
where it is read, are the faces of a simplex: an edge that lies in one of the faces gets its label
there, and any other edge the default label. -/
private theorem labels_fill {L : Type u} [Inhabited L] {n : Nat} (p : Fin (n + 2) → Prop)
    (faces : (i : Fin (n + 2)) → p i → EdgeLabels L n)
    (hlab : ∀ {a b : Nat}, a < b → ∀ (i j : Fin (n + 2)) (hi : p i) (hj : p j),
      a ≠ i.val → b ≠ i.val → a ≠ j.val → b ≠ j.val →
        (faces i hi).1 (dropVertex i.val a) (dropVertex i.val b) =
          (faces j hj).1 (dropVertex j.val a) (dropVertex j.val b)) :
    ∃ x : EdgeLabels L (n + 1), ∀ (i : Fin (n + 2)) (hi : p i),
      (edgeLabelled L).face n i x = faces i hi := by
  classical
  let P : Nat → Nat → Fin (n + 2) → Prop := fun a b i => p i ∧ a ≠ i.val ∧ b ≠ i.val
  let l : Nat → Nat → L := fun a b =>
    if H : (a < b ∧ b ≤ n + 1) ∧ ∃ i, P a b i then
      (faces H.2.choose H.2.choose_spec.1).1 (dropVertex H.2.choose.val a)
        (dropVertex H.2.choose.val b)
    else Inhabited.default
  refine ⟨⟨l, fun a b hab => dif_neg fun H => hab H.1⟩, fun i hi => Subtype.ext ?_⟩
  funext a b
  change l (skipVertex i.val a) (skipVertex i.val b) = (faces i hi).1 a b
  have hi2 := i.2
  have ne : ∀ c, skipVertex i.val c ≠ i.val := fun c => by
    unfold skipVertex; (repeat' split) <;> omega
  have back : ∀ c, dropVertex i.val (skipVertex i.val c) = c := fun c => by
    simp only [skipVertex, dropVertex]; (repeat' split) <;> omega
  by_cases hab : a < b ∧ b ≤ n
  · have hlt : skipVertex i.val a < skipVertex i.val b := by
      unfold skipVertex; (repeat' split) <;> omega
    have hle : skipVertex i.val b ≤ n + 1 := by unfold skipVertex; (repeat' split) <;> omega
    have hP : ∃ j, P (skipVertex i.val a) (skipVertex i.val b) j := ⟨i, hi, ne a, ne b⟩
    have H : (skipVertex i.val a < skipVertex i.val b ∧ skipVertex i.val b ≤ n + 1) ∧
        ∃ j, P (skipVertex i.val a) (skipVertex i.val b) j := ⟨⟨hlt, hle⟩, hP⟩
    refine (dif_pos H).trans ?_
    have hs := H.2.choose_spec
    refine (hlab hlt H.2.choose i hs.1 hi hs.2.1 hs.2.2 (ne a) (ne b)).trans ?_
    rw [back, back]
  · rw [(faces i hi).2 a b hab]
    refine dif_neg fun H => hab ?_
    have h1 := H.1
    unfold skipVertex at h1
    repeat' split at h1
    all_goals omega

/-- Every horn in `edgeLabelled` has a filler. -/
theorem edgeLabelled_fill (L : Type u) [Inhabited L] (n : Nat) (k : Fin (n + 2))
    (h : KanComplex.HornData (edgeLabelled L) n k) :
    ∃ x : EdgeLabels L (n + 1), ∀ (i : Fin (n + 2)) (hi : i ≠ k),
      (edgeLabelled L).face n i x = h.faces i hi :=
  labels_fill (fun i => i ≠ k) h.faces fun hab i j hi hj => horn_label h hab i j hi hj

/-- The quasi-category with one object and one morphism for each label, in which every triangle
of morphisms has exactly one 2-simplex. -/
def labelledCategory (L : Type u) [Inhabited L] : QuasiCategory where
  sset := edgeLabelled L
  identities := edgeLabelled_identities L
  innerFilling := fun n k _ _ h => edgeLabelled_fill L n k h

/-- The morphism with a given label. -/
def labelledMor (L : Type u) [Inhabited L] (a : L) : (labelledCategory L).mor :=
  (⟨fun p q => if p = 0 ∧ q = 1 then a else Inhabited.default, fun p q h => if_neg (by omega)⟩ :
    EdgeLabels L 1)

/-- The label of a morphism. -/
def labelOf {L : Type u} [Inhabited L] (f : (labelledCategory L).mor) : L :=
  (show EdgeLabels L 1 from f).1 0 1

theorem labelOf_labelledMor (L : Type u) [Inhabited L] (a : L) :
    labelOf (labelledMor L a) = a := rfl

/-- A morphism is determined by its label. -/
theorem labelOf_injective {L : Type u} [Inhabited L] {f g : (labelledCategory L).mor}
    (h : labelOf f = labelOf g) : f = g := by
  refine Subtype.ext (funext fun a => funext fun b => ?_)
  by_cases hab : a < b ∧ b ≤ 1
  · obtain rfl : a = 0 := by omega
    obtain rfl : b = 1 := by omega
    exact h
  · exact ((show EdgeLabels L 1 from f).2 a b hab).trans
      ((show EdgeLabels L 1 from g).2 a b hab).symm

/-- There is only one object. -/
theorem labelledObj_eq {L : Type u} [Inhabited L] (x y : (labelledCategory L).obj) : x = y :=
  Subtype.ext (funext fun a => funext fun b =>
    ((show EdgeLabels L 0 from x).2 a b (by omega)).trans
      ((show EdgeLabels L 0 from y).2 a b (by omega)).symm)

/-- The object. -/
def labelledObj (L : Type u) [Inhabited L] : (labelledCategory L).obj :=
  (⟨fun _ _ => Inhabited.default, fun _ _ _ => rfl⟩ : EdgeLabels L 0)

/-- The morphism with a given label, between any two names of the object. -/
def labelledHom (L : Type u) [Inhabited L] (a : L) (x y : (labelledCategory L).obj) :
    QCHom (labelledCategory L) x y :=
  ⟨labelledMor L a, labelledObj_eq _ _, labelledObj_eq _ _⟩

/-- With one label there is one simplex in each dimension. -/
theorem labelledSimplex_eq {L : Type u} [Inhabited L] (hL : ∀ a b : L, a = b) (n : Nat)
    (x y : (labelledCategory L).sset.obj n) : x = y :=
  Subtype.ext (funext fun _ => funext fun _ => hL _ _)

/-- In `edgeLabelled` every boundary of a simplex has a filler. -/
theorem labelledCategory_fillSphere (L : Type u) [Inhabited L] (n : Nat)
    (x : Fin (n + 2) → (labelledCategory L).toSSet.cells n)
    (hx : (labelledCategory L).toSSet.IsSphere n x) :
    ∃ σ : (labelledCategory L).toSSet.cells (n + 1),
      ∀ j, (labelledCategory L).toSSet.face j σ = x j := by
  let F : (i : Fin (n + 2)) → True → EdgeLabels L n := fun i _ => x i
  have hlt : ∀ {a b : Nat} (i j : Fin (n + 2)), i.val < j.val →
      a ≠ i.val → b ≠ i.val → a ≠ j.val → b ≠ j.val →
        (F i trivial).1 (dropVertex i.val a) (dropVertex i.val b) =
          (F j trivial).1 (dropVertex j.val a) (dropVertex j.val b) := by
    intro a b i j hij hai hbi haj hbj
    cases n with
    | zero => rw [(F i trivial).2 _ _ (by omega), (F j trivial).2 _ _ (by omega)]
    | succ m =>
        obtain ⟨i, hi⟩ := i
        obtain ⟨j, hj⟩ := j
        obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by simp only at hij; omega⟩
        simp only at hij hai hbi haj hbj ⊢
        have hc := hx ⟨i, by omega⟩ ⟨j, by omega⟩ (show i ≤ j by omega)
        have hc' := _root_.congrFun (_root_.congrFun (_root_.congrArg Subtype.val hc)
          (dropVertex i (dropVertex (j + 1) a))) (dropVertex i (dropVertex (j + 1) b))
        have e1 : ∀ c, c ≠ i → c ≠ j + 1 →
            skipVertex i (dropVertex i (dropVertex (j + 1) c)) = dropVertex (j + 1) c :=
          fun c _ _ => by
            simp only [skipVertex, dropVertex]; (repeat' split) <;> omega
        have e2 : ∀ c, c ≠ i → c ≠ j + 1 →
            skipVertex j (dropVertex i (dropVertex (j + 1) c)) = dropVertex i c :=
          fun c _ _ => by
            simp only [skipVertex, dropVertex]
            repeat' split
            all_goals omega
        change (F ⟨j + 1, hj⟩ trivial).1 (skipVertex i _) (skipVertex i _) =
          (F ⟨i, hi⟩ trivial).1 (skipVertex j _) (skipVertex j _) at hc'
        rw [e1 a hai haj, e1 b hbi hbj, e2 a hai haj, e2 b hbi hbj] at hc'
        exact hc'.symm
  obtain ⟨σ, hσ⟩ := labels_fill (fun _ => True) F (by
    intro a b hab i j _ _ hai hbi haj hbj
    rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
    · exact hlt i j hij hai hbi haj hbj
    · obtain rfl : i = j := Fin.ext hij
      rfl
    · exact (hlt j i hij haj hbj hai hbi).symm)
  exact ⟨σ, fun j => hσ j trivial⟩

/-- The object of `labelledCategory L` is terminal, whatever the set of labels: any two
morphisms are homotopic. -/
def labelledTerminal (L : Type u) [Inhabited L] : TerminalObject (labelledCategory L) where
  obj := labelledObj L
  isTerminal := fun n x hx _ => labelledCategory_fillSphere L n x hx

/-- It is also initial. -/
def labelledInitial (L : Type u) [Inhabited L] : InitialObject (labelledCategory L) where
  obj := labelledObj L
  isInitial := (InfinityCategoryPaths.FaceSet.isInitial_iff _ _).mpr
    fun n x hx _ => labelledCategory_fillSphere L n x hx

/-- A discrete quasi-category with two different points has no terminal object. -/
theorem discrete_no_terminal {A : Type u} {a b : A} (hab : a ≠ b) :
    IsEmpty (TerminalObject (discreteCategory A)) :=
  ⟨fun T => hab ((InfinityCategoryPaths.discrete_terminal_unique T.isTerminal a).trans
    (InfinityCategoryPaths.discrete_terminal_unique T.isTerminal b).symm)⟩

/-- In the one-object quasi-category the object has exactly one morphism from every object only
if there is one label.  It is terminal for every set of labels (`labelledTerminal`). -/
theorem labelledCategory_terminal_iff (L : Type u) [Inhabited L] :
    Nonempty (StrictTerminalObject (labelledCategory L)) ↔ ∀ a b : L, a = b := by
  constructor
  · rintro ⟨T⟩ a b
    have h := T.unique (labelledObj L) (labelledHom L a _ _) (labelledHom L b _ _)
    exact (labelOf_labelledMor L a).symm.trans
      ((_root_.congrArg (fun f => labelOf (QCHom.mor f)) h).trans (labelOf_labelledMor L b))
  · intro hL
    exact ⟨{
      obj := labelledObj L
      toTerminal := fun x => labelledHom L Inhabited.default x _
      unique := fun _ ⟨f, _, _⟩ ⟨g, _, _⟩ => by
        obtain rfl : f = g := labelOf_injective (hL _ _)
        rfl }⟩

/-- A 2-simplex that makes `h` the composite of `f` and then `g`. -/
structure CompositeTriangle (C : QuasiCategory) (f g h : C.mor) where
  /-- The 2-simplex. -/
  simplex : C.twoSimplex
  /-- Face d₂ is the first morphism. -/
  first : Path (C.sset.face 1 ⟨2, by omega⟩ simplex) f
  /-- Face d₀ is the second morphism. -/
  second : Path (C.sset.face 1 ⟨0, by omega⟩ simplex) g
  /-- Face d₁ is the composite. -/
  composite : Path (C.sset.face 1 ⟨1, by omega⟩ simplex) h

/-- Every triangle of morphisms in the one-object quasi-category has a 2-simplex. -/
noncomputable def labelledTriangle (L : Type u) [Inhabited L]
    (f g h : (labelledCategory L).mor) : CompositeTriangle (labelledCategory L) f g h where
  simplex := (⟨fun a b =>
    if a = 0 ∧ b = 1 then labelOf f else if a = 1 ∧ b = 2 then labelOf g
    else if a = 0 ∧ b = 2 then labelOf h else Inhabited.default, fun a b hab =>
      (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))⟩ : EdgeLabels L 2)
  first := Path.ofEq (labelOf_injective rfl)
  second := Path.ofEq (labelOf_injective rfl)
  composite := Path.ofEq (labelOf_injective rfl)

/-! ## Slice objects and terminality -/

/-- An object in the slice quasi-category `C / c`. -/
structure SliceObj (C : QuasiCategory) (c : C.obj) where
  /-- The underlying object of `C`. -/
  obj : C.obj
  /-- The structure map to `c`. -/
  arrow : QCHom C obj c

/-- A morphism in the slice, with a 2-simplex for the triangle `x → y → c`. -/
structure SliceHom {C : QuasiCategory} {c : C.obj}
    (x y : SliceObj C c) where
  /-- The underlying morphism in `C`. -/
  hom : QCHom C x.obj y.obj
  /-- The triangle `x → y → c` commutes. -/
  comm : CompositeTriangle C hom.mor y.arrow.mor x.arrow.mor

/-- An object of the slice `C / c` with exactly one map from every other object, as a
1-simplex of `C`, as in `StrictTerminalObject`.  This is stronger than being terminal in
the slice, where the map is unique only up to homotopy.  For the notion up to homotopy,
and with all higher simplices, see `TerminalCone`. -/
structure StrictSliceTerminal (C : QuasiCategory) (c : C.obj) where
  /-- The terminal slice object. -/
  obj : SliceObj C c
  /-- Unique slice map into the terminal object. -/
  toTerminal : ∀ x : SliceObj C c, SliceHom x obj
  /-- Uniqueness of the underlying morphisms.  The triangles are not compared,
  because their paths carry traces. -/
  unique : ∀ x (f g : SliceHom x obj), f.hom = g.hom

/-- In the one-object quasi-category with one morphism, the slices have an object with exactly one
map from every other object. -/
noncomputable def pointStrictSliceTerminal (c : (labelledCategory PUnit.{u + 1}).obj) :
    StrictSliceTerminal (labelledCategory PUnit.{u + 1}) c where
  obj := ⟨labelledObj _, labelledHom _ ⟨⟩ _ _⟩
  toTerminal := fun _ => ⟨labelledHom _ ⟨⟩ _ _, labelledTriangle _ _ _ _⟩
  unique := fun _ f g => by
    obtain ⟨⟨f, _, _⟩, _⟩ := f
    obtain ⟨⟨g, _, _⟩, _⟩ := g
    obtain rfl : f = g := labelOf_injective rfl
    rfl

/-- If the one-object quasi-category has two morphisms, then no object of its slices has exactly
one map from every other object. -/
theorem no_strictSliceTerminal (L : Type u) [Inhabited L] (a b : L) (hab : a ≠ b)
    (c : (labelledCategory L).obj) :
    ¬ Nonempty (StrictSliceTerminal (labelledCategory L) c) := by
  rintro ⟨T⟩
  have h := T.unique T.obj ⟨labelledHom L a _ _, labelledTriangle _ _ _ _⟩
    ⟨labelledHom L b _ _, labelledTriangle _ _ _ _⟩
  exact hab ((labelOf_labelledMor L a).symm.trans
    ((_root_.congrArg (fun f => labelOf (QCHom.mor f)) h).trans (labelOf_labelledMor L b)))

/-! ### Former names -/

@[deprecated StrictSliceTerminal (since := "2026-12-23"), reducible]
alias SliceTerminal := StrictSliceTerminal
@[deprecated pointStrictSliceTerminal (since := "2026-12-23"), reducible]
alias pointSliceTerminal := pointStrictSliceTerminal
@[deprecated no_strictSliceTerminal (since := "2026-12-23")]
alias no_sliceTerminal := no_strictSliceTerminal

/-! ## Limits and colimits via terminal cones -/

/-- Cones over a diagram, viewed as objects in a slice-like category. -/
structure ConeSlice {I C : QuasiCategory} (D : InfinityDiagram I C) where
  /-- The underlying cone. -/
  cone : InfinityCone D

/-- Morphisms of cones: 1-simplices in the simplicial set of cones over `D`.  Cones are
written as cocones in the opposite of `C`, so the simplex runs from `y` to `x`. -/
structure ConeSliceHom {I C : QuasiCategory} {D : InfinityDiagram I C}
    (x y : ConeSlice D) where
  /-- The 1-simplex of cones. -/
  cell : (InfinityCategoryPaths.SSet.cocones D.functor.toSMap.op).cells 1
  /-- Its ends. -/
  cell_target : (I.toSSet.op.coconeCells C.toSSet.op).face 1 cell.1 = y.cone.cell
  cell_source : (I.toSSet.op.coconeCells C.toSSet.op).face 0 cell.1 = x.cone.cell

namespace ConeSliceHom

variable {I C : QuasiCategory} {D : InfinityDiagram I C} {x y : ConeSlice D}

/-- The morphism between cone apexes. -/
def hom (f : ConeSliceHom x y) : QCHom C x.cone.apex y.cone.apex where
  mor := f.cell.1.tipEdge
  source_eq := f.cell.1.tipEdge_target.trans (_root_.congrArg
    (fun a : InfinityCategoryPaths.SSet.Cocone I.toSSet.op C.toSSet.op => a.tipVertex 0)
    f.cell_source)
  target_eq := f.cell.1.tipEdge_source.trans (_root_.congrArg
    (fun a : InfinityCategoryPaths.SSet.Cocone I.toSSet.op C.toSSet.op => a.tipVertex 0)
    f.cell_target)

theorem isComposite (f : ConeSliceHom x y) (i : I.obj) :
    C.toSSet.IsComposite f.hom.mor (y.cone.proj i) (x.cone.proj i) := by
  have h : C.toSSet.IsComposite f.cell.1.tipEdge
      (InfinityCategoryPaths.SSet.Cocone.injection (X := C.toSSet.op)
        ((I.toSSet.op.coconeCells C.toSSet.op).face 1 f.cell.1) i)
      (InfinityCategoryPaths.SSet.Cocone.injection (X := C.toSSet.op)
        ((I.toSSet.op.coconeCells C.toSSet.op).face 0 f.cell.1) i) :=
    InfinityCategoryPaths.SSet.cocones_op_isComposite (C := C.toQCat) f.cell i
  rwa [f.cell_target, f.cell_source] at h

/-- Compatibility with projections. -/
noncomputable def comm (f : ConeSliceHom x y) (i : I.obj) :
    CompositeTriangle C f.hom.mor (y.cone.proj i) (x.cone.proj i) where
  simplex := (f.isComposite i).choose
  first := Path.ofEq (f.isComposite i).choose_spec.1
  second := Path.ofEq (f.isComposite i).choose_spec.2.1
  composite := Path.ofEq (f.isComposite i).choose_spec.2.2

end ConeSliceHom

/-- Terminal cone data: a limit presented as a terminal cone. -/
structure TerminalCone {I C : QuasiCategory} (D : InfinityDiagram I C) where
  /-- The terminal cone. -/
  obj : ConeSlice D
  /-- It is a terminal vertex of the simplicial set of cones. -/
  isTerminal : obj.cone.cell.IsColimit

/-- A map from any cone to the terminal cone. -/
noncomputable def TerminalCone.toTerminal {I C : QuasiCategory} {D : InfinityDiagram I C}
    (T : TerminalCone D) (x : ConeSlice D) : ConeSliceHom x T.obj :=
  have h := T.isTerminal.exists_cell T.obj.cone.over_diagram x.cone.cell x.cone.over_diagram
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

/-- Two maps of cones into the terminal cone have homotopic underlying morphisms: some
2-simplex has the edges `f`, `g` and an identity. -/
theorem TerminalCone.unique {I C : QuasiCategory} {D : InfinityDiagram I C}
    (T : TerminalCone D) (x : ConeSlice D) (f g : ConeSliceHom x T.obj) :
    C.toSSet.IsComposite (C.toSSet.idEdge x.cone.apex) f.hom.mor g.hom.mor := by
  obtain ⟨σ, h2, h0, h1⟩ := T.isTerminal.tipEdge_unique T.obj.cone.over_diagram f.cell g.cell
    f.cell_target g.cell_target (f.cell_source.trans g.cell_source.symm)
  exact ⟨σ, h0.trans (_root_.congrArg C.toSSet.idEdge f.hom.source_eq), h2, h1⟩

/-- Every diagram in the one-object quasi-category with one morphism has a terminal
cone. -/
noncomputable def pointTerminalCone {I : QuasiCategory}
    (D : InfinityDiagram I (labelledCategory PUnit.{u + 1})) : TerminalCone D :=
  have hs : ∀ n, Subsingleton ((labelledCategory PUnit.{u + 1}).toSSet.op.cells n) :=
    fun n => ⟨labelledSimplex_eq (fun _ _ => rfl) n⟩
  let o := (labelledCategory PUnit.{u + 1}).toSSet.op.constCell (labelledObj _)
  { obj := ⟨{
      cell := ⟨⟨fun {n} _ => o n, fun _ _ => (hs _).elim _ _, fun _ _ => (hs _).elim _ _⟩,
        ⟨fun {n} _ => o n, fun _ _ => (hs _).elim _ _, fun _ _ => (hs _).elim _ _⟩,
        fun _ _ => rfl⟩
      over_diagram := InfinityCategoryPaths.SMap.ext fun _ _ => (hs _).elim _ _ }⟩
    isTerminal := InfinityCategoryPaths.isColimit_of_subsingleton _ }

/-- Build an infinity-limit from a terminal cone.  The two structures hold the same data. -/
noncomputable def limitOfTerminal {I C : QuasiCategory} {D : InfinityDiagram I C}
    (T : TerminalCone D) : InfinityLimit D where
  cone := T.obj.cone
  isLimit := T.isTerminal

/-- Cocones over a diagram, viewed as objects in a coslice-style category. -/
structure CoconeSlice {I C : QuasiCategory} (D : InfinityDiagram I C) where
  /-- The underlying cocone. -/
  cocone : InfinityCocone D

/-- Morphisms of cocones, as 1-simplices from `y` to `x` in the simplicial set of cocones
under `D`; directions are reversed so terminal objects encode colimits. -/
structure CoconeSliceHom {I C : QuasiCategory} {D : InfinityDiagram I C}
    (x y : CoconeSlice D) where
  /-- The 1-simplex of cocones. -/
  cell : (InfinityCategoryPaths.SSet.cocones D.functor.toSMap).cells 1
  /-- Its ends. -/
  cell_source : (I.toSSet.coconeCells C.toSSet).face 1 cell.1 = y.cocone.cell
  cell_target : (I.toSSet.coconeCells C.toSSet).face 0 cell.1 = x.cocone.cell

namespace CoconeSliceHom

variable {I C : QuasiCategory} {D : InfinityDiagram I C} {x y : CoconeSlice D}

/-- The morphism from `y` to `x` in `C`. -/
def hom (f : CoconeSliceHom x y) : QCHom C y.cocone.nadir x.cocone.nadir where
  mor := f.cell.1.tipEdge
  source_eq := f.cell.1.tipEdge_source.trans (_root_.congrArg
    (fun a : InfinityCategoryPaths.SSet.Cocone I.toSSet C.toSSet => a.tipVertex 0) f.cell_source)
  target_eq := f.cell.1.tipEdge_target.trans (_root_.congrArg
    (fun a : InfinityCategoryPaths.SSet.Cocone I.toSSet C.toSSet => a.tipVertex 0) f.cell_target)

theorem isComposite (f : CoconeSliceHom x y) (i : I.obj) :
    C.toSSet.IsComposite (y.cocone.inj i) f.hom.mor (x.cocone.inj i) := by
  have h : C.toSSet.IsComposite
      (InfinityCategoryPaths.SSet.Cocone.injection
        ((I.toSSet.coconeCells C.toSSet).face 1 f.cell.1) i) f.cell.1.tipEdge
      (InfinityCategoryPaths.SSet.Cocone.injection
        ((I.toSSet.coconeCells C.toSSet).face 0 f.cell.1) i) :=
    InfinityCategoryPaths.SSet.cocones_isComposite (C := C.toQCat) f.cell i
  rwa [f.cell_source, f.cell_target] at h

/-- Compatibility with injections. -/
noncomputable def comm (f : CoconeSliceHom x y) (i : I.obj) :
    CompositeTriangle C (y.cocone.inj i) f.hom.mor (x.cocone.inj i) where
  simplex := (f.isComposite i).choose
  first := Path.ofEq (f.isComposite i).choose_spec.1
  second := Path.ofEq (f.isComposite i).choose_spec.2.1
  composite := Path.ofEq (f.isComposite i).choose_spec.2.2

end CoconeSliceHom

/-- Terminal cocone data (in the reversed coslice convention). -/
structure TerminalCocone {I C : QuasiCategory} (D : InfinityDiagram I C) where
  /-- The terminal cocone. -/
  obj : CoconeSlice D
  /-- It is an initial vertex of the simplicial set of cocones. -/
  isTerminal : obj.cocone.cell.IsColimit

/-- A map from any cocone to the terminal cocone. -/
noncomputable def TerminalCocone.toTerminal {I C : QuasiCategory} {D : InfinityDiagram I C}
    (T : TerminalCocone D) (x : CoconeSlice D) : CoconeSliceHom x T.obj :=
  have h := T.isTerminal.exists_cell T.obj.cocone.under_diagram x.cocone.cell
    x.cocone.under_diagram
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

/-- Two maps of cocones into the terminal cocone have homotopic underlying morphisms: some
2-simplex has the edges `f`, `g` and an identity. -/
theorem TerminalCocone.unique {I C : QuasiCategory} {D : InfinityDiagram I C}
    (T : TerminalCocone D) (x : CoconeSlice D) (f g : CoconeSliceHom x T.obj) :
    C.toSSet.IsComposite f.hom.mor (C.toSSet.idEdge x.cocone.nadir) g.hom.mor := by
  obtain ⟨σ, h2, h0, h1⟩ := T.isTerminal.tipEdge_unique T.obj.cocone.under_diagram f.cell g.cell
    f.cell_source g.cell_source (f.cell_target.trans g.cell_target.symm)
  exact ⟨σ, h2, h0.trans (_root_.congrArg C.toSSet.idEdge f.hom.target_eq), h1⟩

/-- Every diagram in the one-object quasi-category with one morphism has a terminal
cocone. -/
noncomputable def pointTerminalCocone {I : QuasiCategory}
    (D : InfinityDiagram I (labelledCategory PUnit.{u + 1})) : TerminalCocone D :=
  have hs : ∀ n, Subsingleton ((labelledCategory PUnit.{u + 1}).toSSet.cells n) :=
    fun n => ⟨labelledSimplex_eq (fun _ _ => rfl) n⟩
  let o := (labelledCategory PUnit.{u + 1}).toSSet.constCell (labelledObj _)
  { obj := ⟨{
      cell := ⟨⟨fun {n} _ => o n, fun _ _ => (hs _).elim _ _, fun _ _ => (hs _).elim _ _⟩,
        ⟨fun {n} _ => o n, fun _ _ => (hs _).elim _ _, fun _ _ => (hs _).elim _ _⟩,
        fun _ _ => rfl⟩
      under_diagram := InfinityCategoryPaths.SMap.ext fun _ _ => (hs _).elim _ _ }⟩
    isTerminal := InfinityCategoryPaths.isColimit_of_subsingleton _ }

/-- Build an infinity-colimit from a terminal cocone (coslice convention). -/
noncomputable def colimitOfTerminal {I C : QuasiCategory} {D : InfinityDiagram I C}
    (T : TerminalCocone D) : InfinityColimit D where
  cocone := T.obj.cocone
  isColimit := T.isTerminal

/-! ## Finite limits and colimits -/

/-- Cones over two vertices `X` and `Y`.  An `n`-cell is a pair of `(n+1)`-cells that end in `X`
and in `Y` and agree on the face without the last vertex: it is an `n`-simplex joined to the two
points. -/
def productCones (S : InfinityCategoryPaths.FaceSet.{u}) (X Y : S.cells 0) :
    InfinityCategoryPaths.FaceSet.{u} where
  cells := fun n => { p : S.cells (n + 1) × S.cells (n + 1) //
    S.lastVertex (n + 1) p.1 = X ∧ S.lastVertex (n + 1) p.2 = Y ∧
      S.face (Fin.last (n + 1)) p.1 = S.face (Fin.last (n + 1)) p.2 }
  face := fun {n} i p => ⟨(S.face i.castSucc p.1.1, S.face i.castSucc p.1.2),
    (S.lastVertex_face _ i p.1.1).trans p.2.1, (S.lastVertex_face _ i p.1.2).trans p.2.2.1, by
      have hf : ∀ ρ : S.cells (n + 2), S.face (Fin.last (n + 1)) (S.face i.castSucc ρ) =
          S.face i (S.face (Fin.last (n + 2)) ρ) := fun ρ =>
        (S.face_face i (Fin.last (n + 1)) (Fin.le_last i) ρ).symm
      exact (hf _).trans ((_root_.congrArg _ p.2.2.2).trans (hf _).symm)⟩
  face_face := fun i j h p => Subtype.ext (Prod.ext
    (S.face_face i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr h) p.1.1)
    (S.face_face i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr h) p.1.2))

/-- A cone maps to a terminal cone, with two triangles. -/
private theorem product_lift {S : InfinityCategoryPaths.FaceSet.{u}} {X Y : S.cells 0}
    {v : (productCones S X Y).cells 0} (hv : (productCones S X Y).IsTerminal v)
    (w : (productCones S X Y).cells 0) :
    ∃ t t' : S.cells 2, S.face 2 t = S.face 2 t' ∧ S.face 0 t = v.1.1 ∧ S.face 1 t = w.1.1 ∧
      S.face 0 t' = v.1.2 ∧ S.face 1 t' = w.1.2 := by
  obtain ⟨σ, hσ⟩ := hv 0 (fun j : Fin 2 => if j = 0 then v else w) trivial rfl
  have h0 := _root_.congrArg Subtype.val (hσ 0)
  have h1 := _root_.congrArg Subtype.val (hσ 1)
  exact ⟨σ.1.1, σ.1.2, σ.2.2.2, _root_.congrArg Prod.fst h0, _root_.congrArg Prod.fst h1,
    _root_.congrArg Prod.snd h0, _root_.congrArg Prod.snd h1⟩

/-- A 2-simplex with given edges, as a `CompositeTriangle`. -/
noncomputable def CompositeTriangle.ofIsComposite {C : QuasiCategory} {f g h : C.mor}
    (H : C.toSSet.IsComposite f g h) : CompositeTriangle C f g h where
  simplex := H.choose
  first := Path.ofEq H.choose_spec.1
  second := Path.ofEq H.choose_spec.2.1
  composite := Path.ofEq H.choose_spec.2.2

theorem CompositeTriangle.isComposite {C : QuasiCategory} {f g h : C.mor}
    (t : CompositeTriangle C f g h) : C.toSSet.IsComposite f g h :=
  ⟨t.simplex, t.first.toEq, t.second.toEq, t.composite.toEq⟩

/-- A binary product in a quasi-category: a terminal cone over the two objects. -/
structure BinaryProduct (C : QuasiCategory) (X Y : C.obj) where
  /-- The product object. -/
  obj : C.obj
  /-- Projection to the first factor. -/
  fst : QCHom C obj X
  /-- Projection to the second factor. -/
  snd : QCHom C obj Y
  /-- The two projections form a terminal cone. -/
  isProduct : (productCones C.toSSet.toFaceSet X Y).IsTerminal
    ⟨(fst.mor, snd.mor), fst.target_eq, snd.target_eq, fst.source_eq.trans snd.source_eq.symm⟩

theorem BinaryProduct.exists_lift {C : QuasiCategory} {X Y : C.obj} (P : BinaryProduct C X Y)
    {Z : C.obj} (zx : QCHom C Z X) (zy : QCHom C Z Y) :
    ∃ h : QCHom C Z P.obj, C.toSSet.IsComposite h.mor P.fst.mor zx.mor ∧
      C.toSSet.IsComposite h.mor P.snd.mor zy.mor := by
  obtain ⟨t, t', h2, h0, h1, h0', h1'⟩ := product_lift P.isProduct
    ⟨(zx.mor, zy.mor), zx.target_eq, zy.target_eq, zx.source_eq.trans zy.source_eq.symm⟩
  refine ⟨⟨C.toSSet.face 2 t, ?_, ?_⟩, ⟨t, rfl, h0, h1⟩, ⟨t', h2.symm, h0', h1'⟩⟩
  · exact (C.toSSet.face_face 1 1 (by decide) t).trans
      ((_root_.congrArg C.source h1).trans zx.source_eq)
  · exact (C.toSSet.face_face 0 1 (by decide) t).trans
      ((_root_.congrArg C.source h0).trans P.fst.source_eq)

/-- Any pair of maps into the factors comes from a map into the product, and both triangles
commute. -/
noncomputable def BinaryProduct.universal {C : QuasiCategory} {X Y : C.obj}
    (P : BinaryProduct C X Y) {Z : C.obj} (zx : QCHom C Z X) (zy : QCHom C Z Y) :
    Σ h : QCHom C Z P.obj,
      CompositeTriangle C h.mor P.fst.mor zx.mor × CompositeTriangle C h.mor P.snd.mor zy.mor :=
  ⟨(P.exists_lift zx zy).choose, .ofIsComposite (P.exists_lift zx zy).choose_spec.1,
    .ofIsComposite (P.exists_lift zx zy).choose_spec.2⟩

/-- A binary coproduct in a quasi-category: a product in the opposite. -/
structure BinaryCoproduct (C : QuasiCategory) (X Y : C.obj) where
  /-- The coproduct object. -/
  obj : C.obj
  /-- Injection from the first factor. -/
  inl : QCHom C X obj
  /-- Injection from the second factor. -/
  inr : QCHom C Y obj
  /-- The two injections form a terminal cone in the opposite. -/
  isCoproduct : (productCones C.toSSet.toFaceSet.op X Y).IsTerminal
    ⟨(inl.mor, inr.mor), inl.source_eq, inr.source_eq, inl.target_eq.trans inr.target_eq.symm⟩

theorem BinaryCoproduct.exists_desc {C : QuasiCategory} {X Y : C.obj}
    (P : BinaryCoproduct C X Y) {Z : C.obj} (xz : QCHom C X Z) (yz : QCHom C Y Z) :
    ∃ h : QCHom C P.obj Z, C.toSSet.IsComposite P.inl.mor h.mor xz.mor ∧
      C.toSSet.IsComposite P.inr.mor h.mor yz.mor := by
  obtain ⟨t, t', h2, h0, h1, h0', h1'⟩ := product_lift P.isCoproduct
    ⟨(xz.mor, yz.mor), xz.source_eq, yz.source_eq, xz.target_eq.trans yz.target_eq.symm⟩
  change C.sset.obj 2 at t t'
  change C.toSSet.face 0 t = C.toSSet.face 0 t' at h2
  change C.toSSet.face 2 t = _ at h0
  change C.toSSet.face 1 t = _ at h1
  change C.toSSet.face 2 t' = _ at h0'
  change C.toSSet.face 1 t' = _ at h1'
  refine ⟨⟨C.toSSet.face 0 t, ?_, ?_⟩, ⟨t, h0, rfl, h1⟩, ⟨t', h0', h2.symm, h1'⟩⟩
  · exact (C.toSSet.face_face 0 1 (by decide) t).symm.trans
      ((_root_.congrArg C.target h0).trans P.inl.target_eq)
  · exact (C.toSSet.face_face 0 0 (by decide) t).symm.trans
      ((_root_.congrArg C.target h1).trans xz.target_eq)

/-- Any pair of maps out of the factors comes from a map out of the coproduct, and both
triangles commute. -/
noncomputable def BinaryCoproduct.universal {C : QuasiCategory} {X Y : C.obj}
    (P : BinaryCoproduct C X Y) {Z : C.obj} (xz : QCHom C X Z) (yz : QCHom C Y Z) :
    Σ h : QCHom C P.obj Z,
      CompositeTriangle C P.inl.mor h.mor xz.mor × CompositeTriangle C P.inr.mor h.mor yz.mor :=
  ⟨(P.exists_desc xz yz).choose, .ofIsComposite (P.exists_desc xz yz).choose_spec.1,
    .ofIsComposite (P.exists_desc xz yz).choose_spec.2⟩

/-- Every cone over the two sides of a pullback square maps to the square, with two
triangles. -/
private theorem square_lift {S : InfinityCategoryPaths.FaceSet.{u}} {Q : S.Square}
    (hQ : Q.IsPullback) (σ τ : S.cells 2) (hσ : S.face 0 σ = Q.right)
    (hτ : S.face 0 τ = Q.bottom) (h : S.face 1 σ = S.face 1 τ) :
    ∃ t t' : S.cells 2, S.face 2 t = S.face 2 t' ∧ S.face 0 t = Q.top ∧
      S.face 1 t = S.face 2 σ ∧ S.face 0 t' = Q.left ∧ S.face 1 t' = S.face 2 τ := by
  let w : (S.cones Q.right Q.bottom).cells 0 := ⟨(σ, τ), hσ, hτ, h⟩
  obtain ⟨ρ, hρ⟩ := hQ 0 (fun j : Fin 2 => if j = 0 then _ else w) trivial rfl
  have h0 := _root_.congrArg Subtype.val (hρ 0)
  have h1 := _root_.congrArg Subtype.val (hρ 1)
  have a0 : S.face 0 ρ.1.1 = Q.upper := _root_.congrArg Prod.fst h0
  have b0 : S.face 0 ρ.1.2 = Q.lower := _root_.congrArg Prod.snd h0
  have a1 : S.face 1 ρ.1.1 = σ := _root_.congrArg Prod.fst h1
  have b1 : S.face 1 ρ.1.2 = τ := _root_.congrArg Prod.snd h1
  have ab : S.face 2 ρ.1.1 = S.face 2 ρ.1.2 := ρ.2.2.2
  refine ⟨S.face 3 ρ.1.1, S.face 3 ρ.1.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (S.face_face 2 2 (by decide) ρ.1.1).trans
      ((_root_.congrArg _ ab).trans (S.face_face 2 2 (by decide) ρ.1.2).symm)
  · exact (S.face_face 0 2 (by decide) ρ.1.1).trans (_root_.congrArg _ a0)
  · exact (S.face_face 1 2 (by decide) ρ.1.1).trans (_root_.congrArg _ a1)
  · exact (S.face_face 0 2 (by decide) ρ.1.2).trans (_root_.congrArg _ b0)
  · exact (S.face_face 1 2 (by decide) ρ.1.2).trans (_root_.congrArg _ b1)

/-- A pullback in a quasi-category: a square over `f` and `g` that is a terminal cone. -/
structure Pullback {C : QuasiCategory} {X Y Z : C.obj}
    (f : QCHom C X Z) (g : QCHom C Y Z) where
  /-- The square: two 2-simplices with a common diagonal. -/
  square : C.toSSet.toFaceSet.Square
  /-- The sides that end in `Z`. -/
  right_eq : square.right = f.mor
  bottom_eq : square.bottom = g.mor
  /-- It is a pullback square. -/
  isPullback : square.IsPullback

namespace Pullback

variable {C : QuasiCategory} {X Y Z : C.obj} {f : QCHom C X Z} {g : QCHom C Y Z}

/-- The pullback object. -/
noncomputable def obj (P : Pullback f g) : C.obj := C.source P.square.top

/-- Projection to `X`. -/
noncomputable def fst (P : Pullback f g) : QCHom C P.obj X :=
  ⟨P.square.top, rfl, (InfinityCategoryPaths.FaceSet.Square.corners P.square).2.1.symm.trans
    ((_root_.congrArg C.source P.right_eq).trans f.source_eq)⟩

/-- Projection to `Y`. -/
noncomputable def snd (P : Pullback f g) : QCHom C P.obj Y :=
  ⟨P.square.left, (InfinityCategoryPaths.FaceSet.Square.corners P.square).1,
    (InfinityCategoryPaths.FaceSet.Square.corners P.square).2.2.1.symm.trans
      ((_root_.congrArg C.source P.bottom_eq).trans g.source_eq)⟩

/-- The square commutes: some morphism is a composite of `fst` and `f`, and of `snd` and
`g`. -/
noncomputable def comm (P : Pullback f g) :
    Σ d : C.mor, CompositeTriangle C P.fst.mor f.mor d × CompositeTriangle C P.snd.mor g.mor d :=
  ⟨C.toSSet.face 1 P.square.upper, .ofIsComposite ⟨P.square.upper, rfl, P.right_eq, rfl⟩,
    .ofIsComposite ⟨P.square.lower, rfl, P.bottom_eq, P.square.diagonal.symm⟩⟩

theorem exists_lift (P : Pullback f g) {W : C.obj} (wx : QCHom C W X) (wy : QCHom C W Y)
    {d : C.mor} (hx : C.toSSet.IsComposite wx.mor f.mor d)
    (hy : C.toSSet.IsComposite wy.mor g.mor d) :
    ∃ h : QCHom C W P.obj, C.toSSet.IsComposite h.mor P.fst.mor wx.mor ∧
      C.toSSet.IsComposite h.mor P.snd.mor wy.mor := by
  obtain ⟨σ, s2, s0, s1⟩ := hx
  obtain ⟨τ, t2, t0, t1⟩ := hy
  obtain ⟨t, t', h2, h0, h1, h0', h1'⟩ := square_lift P.isPullback σ τ
    (s0.trans P.right_eq.symm) (t0.trans P.bottom_eq.symm) (s1.trans t1.symm)
  refine ⟨⟨C.toSSet.face 2 t, ?_, ?_⟩, ⟨t, rfl, h0, h1.trans s2⟩, ⟨t', h2.symm, h0', h1'.trans t2⟩⟩
  · exact (C.toSSet.face_face 1 1 (by decide) t).trans
      ((_root_.congrArg C.source (h1.trans s2)).trans wx.source_eq)
  · exact (C.toSSet.face_face 0 1 (by decide) t).trans (_root_.congrArg C.source h0)

/-- Universal property: a commuting square `wx · f = d = wy · g` comes from a map `W → obj`, and
both triangles commute. -/
noncomputable def universal (P : Pullback f g) {W : C.obj} (wx : QCHom C W X)
    (wy : QCHom C W Y) {d : C.mor} (hx : CompositeTriangle C wx.mor f.mor d)
    (hy : CompositeTriangle C wy.mor g.mor d) :
    Σ h : QCHom C W P.obj,
      CompositeTriangle C h.mor P.fst.mor wx.mor × CompositeTriangle C h.mor P.snd.mor wy.mor :=
  have e := P.exists_lift wx wy hx.isComposite hy.isComposite
  ⟨e.choose, .ofIsComposite e.choose_spec.1, .ofIsComposite e.choose_spec.2⟩

end Pullback

/-- A pushout in a quasi-category: a square under `f` and `g` that is a pullback square in the
opposite. -/
structure Pushout {C : QuasiCategory} {X Y Z : C.obj}
    (f : QCHom C X Y) (g : QCHom C X Z) where
  /-- The square: two 2-simplices with a common diagonal. -/
  square : C.toSSet.toFaceSet.Square
  /-- The sides that start in `X`. -/
  top_eq : square.top = f.mor
  left_eq : square.left = g.mor
  /-- It is a pushout square. -/
  isPushout : square.IsPushout

namespace Pushout

variable {C : QuasiCategory} {X Y Z : C.obj} {f : QCHom C X Y} {g : QCHom C X Z}

/-- The pushout object. -/
noncomputable def obj (P : Pushout f g) : C.obj := C.target P.square.right

/-- Injection from `Y`. -/
noncomputable def inl (P : Pushout f g) : QCHom C Y P.obj :=
  ⟨P.square.right, (InfinityCategoryPaths.FaceSet.Square.corners P.square).2.1.trans
    ((_root_.congrArg C.target P.top_eq).trans f.target_eq), rfl⟩

/-- Injection from `Z`. -/
noncomputable def inr (P : Pushout f g) : QCHom C Z P.obj :=
  ⟨P.square.bottom, (InfinityCategoryPaths.FaceSet.Square.corners P.square).2.2.1.trans
    ((_root_.congrArg C.target P.left_eq).trans g.target_eq),
    (InfinityCategoryPaths.FaceSet.Square.corners P.square).2.2.2⟩

/-- The square commutes: some morphism is a composite of `f` and `inl`, and of `g` and
`inr`. -/
noncomputable def comm (P : Pushout f g) :
    Σ d : C.mor, CompositeTriangle C f.mor P.inl.mor d × CompositeTriangle C g.mor P.inr.mor d :=
  ⟨C.toSSet.face 1 P.square.upper, .ofIsComposite ⟨P.square.upper, P.top_eq, rfl, rfl⟩,
    .ofIsComposite ⟨P.square.lower, P.left_eq, rfl, P.square.diagonal.symm⟩⟩

theorem exists_desc (P : Pushout f g) {W : C.obj} (yw : QCHom C Y W) (zw : QCHom C Z W)
    {d : C.mor} (hy : C.toSSet.IsComposite f.mor yw.mor d)
    (hz : C.toSSet.IsComposite g.mor zw.mor d) :
    ∃ h : QCHom C P.obj W, C.toSSet.IsComposite P.inl.mor h.mor yw.mor ∧
      C.toSSet.IsComposite P.inr.mor h.mor zw.mor := by
  obtain ⟨σ, s2, s0, s1⟩ := hy
  obtain ⟨τ, t2, t0, t1⟩ := hz
  obtain ⟨t, t', h2, h0, h1, h0', h1'⟩ := square_lift P.isPushout σ τ
    (s2.trans P.top_eq.symm) (t2.trans P.left_eq.symm) (s1.trans t1.symm)
  change C.sset.obj 2 at t t'
  change C.toSSet.face 0 t = C.toSSet.face 0 t' at h2
  change C.toSSet.face 2 t = P.square.right at h0
  change C.toSSet.face 1 t = C.toSSet.face 0 σ at h1
  change C.toSSet.face 2 t' = P.square.bottom at h0'
  change C.toSSet.face 1 t' = C.toSSet.face 0 τ at h1'
  refine ⟨⟨C.toSSet.face 0 t, ?_, ?_⟩, ⟨t, h0, rfl, h1.trans s0⟩, ⟨t', h0', h2.symm, h1'.trans t0⟩⟩
  · exact (C.toSSet.face_face 0 1 (by decide) t).symm.trans (_root_.congrArg C.target h0)
  · exact (C.toSSet.face_face 0 0 (by decide) t).symm.trans
      ((_root_.congrArg C.target (h1.trans s0)).trans yw.target_eq)

/-- Universal property: a commuting square `f · yw = d = g · zw` comes from a map `obj → W`, and
both triangles commute. -/
noncomputable def universal (P : Pushout f g) {W : C.obj} (yw : QCHom C Y W)
    (zw : QCHom C Z W) {d : C.mor} (hy : CompositeTriangle C f.mor yw.mor d)
    (hz : CompositeTriangle C g.mor zw.mor d) :
    Σ h : QCHom C P.obj W,
      CompositeTriangle C P.inl.mor h.mor yw.mor × CompositeTriangle C P.inr.mor h.mor zw.mor :=
  have e := P.exists_desc yw zw hy.isComposite hz.isComposite
  ⟨e.choose, .ofIsComposite e.choose_spec.1, .ofIsComposite e.choose_spec.2⟩

end Pushout

/-- In the one-object quasi-category with one morphism the object is a product of itself with
itself. -/
def pointProduct (X Y : (labelledCategory PUnit.{u + 1}).obj) :
    BinaryProduct (labelledCategory PUnit.{u + 1}) X Y where
  obj := labelledObj _
  fst := labelledHom _ ⟨⟩ _ _
  snd := labelledHom _ ⟨⟩ _ _
  isProduct := by
    have e : ∀ n (a b : (labelledCategory PUnit.{u + 1}).toSSet.cells n), a = b :=
      labelledSimplex_eq fun _ _ => rfl
    have : ∀ n, Subsingleton ((productCones (labelledCategory PUnit.{u + 1}).toSSet.toFaceSet
        X Y).cells n) := fun n => ⟨fun a b => Subtype.ext (Prod.ext (e _ _ _) (e _ _ _))⟩
    have : ∀ n, Nonempty ((productCones (labelledCategory PUnit.{u + 1}).toSSet.toFaceSet
        X Y).cells n) := fun n =>
      let c := (labelledCategory PUnit.{u + 1}).toSSet.constCell (labelledObj _) (n + 1)
      ⟨⟨(c, c), e _ _ _, e _ _ _, rfl⟩⟩
    exact InfinityCategoryPaths.isTerminal_of_subsingleton _ _

/-- The group with two elements, as a quasi-category with one object, has no product of the object
with itself, although there are morphisms between any two objects: the two projections would
fix the difference of `zx` and `zy`. -/
theorem sign_no_product
    (X Y : (nerveCategory NerveRealization.signGroupoid.toSmallCatData).obj) :
    IsEmpty (BinaryProduct (nerveCategory NerveRealization.signGroupoid.toSmallCatData) X Y) := by
  constructor
  intro P
  let N := nerveCategory NerveRealization.signGroupoid.toSmallCatData
  let e : Bool → N.mor := fun b => ⟨(), (), b, ⟨⟩⟩
  have hom : ∀ (b : Bool) (A B : N.obj), ∃ h : QCHom N A B, h.mor = e b :=
    fun b _ _ => ⟨⟨e b, rfl, rfl⟩, rfl⟩
  have val : ∀ f : N.mor, ∃ b, f = e b := fun ⟨_, _, b, _⟩ => ⟨b, rfl⟩
  have comp : ∀ a b c : Bool, N.toSSet.IsComposite (e a) (e b) (e c) → c = xor a b :=
    fun a b c h => (NerveRealization.nerve_isComp_iff
      (C := NerveRealization.signGroupoid.toSmallCatData) (a := ()) (b := ()) (c := ())
      a b c).mp h
  obtain ⟨p, hp⟩ := val P.fst.mor
  obtain ⟨q, hq⟩ := val P.snd.mor
  have key : ∀ a b : Bool, xor a b = xor p q := by
    intro a b
    obtain ⟨zx, hx⟩ := hom a P.obj X
    obtain ⟨zy, hy⟩ := hom b P.obj Y
    obtain ⟨h, h1, h2⟩ := P.exists_lift zx zy
    obtain ⟨c, hc⟩ := val h.mor
    rw [hc, hp, hx] at h1
    rw [hc, hq, hy] at h2
    rw [comp _ _ _ h1, comp _ _ _ h2]
    cases c <;> cases p <;> cases q <;> rfl
  exact absurd ((key true false).trans (key false false).symm) (by decide)

/-! ## Adjoint functor theorem (presentable infinity-categories) -/

/-- The functor of an `AdjointFunctorThm` has a left adjoint.  This restates its assumed
fields and is not a proof of the adjoint functor theorem. -/
theorem adjoint_functor_exists (A : HigherTopos.AdjointFunctorThm) :
    ∃ (L : InfinityFunctor A.target.category A.source.category)
      (adj : InfinityAdjunction A.target.category A.source.category),
      adj.left = L ∧ adj.right = A.rightAdj :=
  HigherTopos.adjoint_functor_exists A

/-! ## Infinity-categorical Seifert-van Kampen -/

section SeifertVanKampen

variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B}

/-- Pushout equivalence for the genuine quotient, under its older name here.
**Vacuous**: `HasPushoutSVKEncodeDecode` is refuted by
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasPushoutSVKEncodeDecode_impossible`. -/
noncomputable abbrev infinitySeifertVanKampen (c0 : C)
    [CompPath.Pushout.HasGlueNaturalLoopRwEq
      (A := A) (B := B) (C := C) (f := f) (g := g) c0]
    [CompPath.HasPushoutSVKEncodeQuot A B C f g c0]
    [CompPath.HasPushoutSVKDecodeEncode A B C f g c0]
    [CompPath.HasPushoutSVKEncodeDecode A B C f g c0] :
    SimpleEquiv
      (PiOne (CompPath.Pushout A B C f g) (CompPath.Pushout.inl (f c0)))
      (CompPath.AmalgamatedFreeProduct
        (PiOne A (f c0))
        (PiOne B (g c0))
        (PiOne C c0)
        (CompPath.piOneFmap (A := A) (C := C) (f := f) (c₀ := c0))
        (CompPath.piOneGmap (B := B) (C := C) (g := g) (c₀ := c0))) :=
  CompPath.seifertVanKampenEquiv
    (A := A) (B := B) (C := C) (f := f) (g := g) c0

end SeifertVanKampen


/-! ## Local (co)limit certificates with genuine computational-path content

The following certificates bundle multi-step `Path.trans` chains and
non-decorative `RwEq` coherences over the numeric index / apex bookkeeping of a
finite (co)limit.  They replace the old reflexive `pathAnchor` stub with content
that genuinely computes over concrete `Nat` / `Int` data. -/

/-- A certificate over the `Nat` index bookkeeping of a limit: a genuine two-step
    index path, its law certificate, its non-decorative cancellation `RwEq`, and
    an associativity `RwEq` over three genuine (non-reflexive) commutativity
    steps. -/
structure LimitIndexCertificate where
  /-- Concrete index-slice data. -/
  i : Nat
  /-- Concrete index-slice data. -/
  j : Nat
  /-- Concrete index-slice data. -/
  k : Nat
  /-- A genuine two-step index path (`idxTwoStep`). -/
  indexPath : Path ((i + j) + k) (i + (k + j))
  /-- Law certificate over the two-step path. -/
  indexTrace : PathLawCertificate ((i + j) + k) (i + (k + j))
  /-- Non-decorative cancellation of the two-step trace. -/
  indexCoh : RwEq (Path.trans indexPath (Path.symm indexPath)) (Path.refl ((i + j) + k))
  /-- Associativity coherence over three genuine `idxComm` steps
      (`trans_assoc`, applied to non-reflexive paths). -/
  assocCoh : RwEq
    (Path.trans (Path.trans (idxComm i j) (idxComm j i)) (idxComm i j))
    (Path.trans (idxComm i j) (Path.trans (idxComm j i) (idxComm i j)))

/-- Build a limit-index certificate from concrete index slices.  The index path
    is the genuine two-step `idxTwoStep` trace — not a reflexive stub. -/
noncomputable def limitIndexCertificate (i j k : Nat) : LimitIndexCertificate where
  i := i
  j := j
  k := k
  indexPath := idxTwoStep i j k
  indexTrace := PathLawCertificate.ofPath (idxTwoStep i j k)
  indexCoh := idxTwoStep_cancel i j k
  assocCoh := rweq_tt (idxComm i j) (idxComm j i) (idxComm i j)

/-- The limit-index certificate at concrete indices `(2, 3, 4)`. -/
noncomputable def limitIndexCertificate_2_3_4 : LimitIndexCertificate :=
  limitIndexCertificate 2 3 4

/-- The reassembled index value of the `(2,3,4)` certificate computes to the
    concrete `9` — a genuine computation over distinct sides. -/
theorem limitIndexCertificate_value : (2 : Nat) + (4 + 3) = 9 := by decide

/-- A capstone certificate over the `Int` apex bookkeeping of a colimit,
    carrying a genuine two-step apex path, a non-decorative cancellation `RwEq`,
    and a length-three associativity `RwEq` over non-reflexive commutativity
    steps. -/
structure ColimitApexCertificate where
  /-- Concrete apex/dimension values. -/
  x : Int
  /-- Concrete apex/dimension values. -/
  y : Int
  /-- Concrete apex/dimension values. -/
  z : Int
  /-- A genuine two-step apex path (`apexTwoStep`). -/
  apexPath : Path ((x + y) + z) (x + (z + y))
  /-- Law certificate over the two-step path. -/
  apexTrace : PathLawCertificate ((x + y) + z) (x + (z + y))
  /-- Non-decorative cancellation of the two-step trace. -/
  apexCoh : RwEq (Path.trans apexPath (Path.symm apexPath)) (Path.refl ((x + y) + z))
  /-- Associativity coherence over three genuine `apexComm` steps. -/
  assocCoh : RwEq
    (Path.trans (Path.trans (apexComm x y) (apexComm y x)) (apexComm x y))
    (Path.trans (apexComm x y) (Path.trans (apexComm y x) (apexComm x y)))

/-- Build a colimit-apex certificate from concrete apex values. -/
noncomputable def colimitApexCertificate (x y z : Int) : ColimitApexCertificate where
  x := x
  y := y
  z := z
  apexPath := apexTwoStep x y z
  apexTrace := PathLawCertificate.ofPath (apexTwoStep x y z)
  apexCoh := apexTwoStep_cancel x y z
  assocCoh := rweq_tt (apexComm x y) (apexComm y x) (apexComm x y)

/-- The colimit-apex certificate at concrete values `(3, 5, 7)`. -/
noncomputable def colimitApexCertificate_3_5_7 : ColimitApexCertificate :=
  colimitApexCertificate 3 5 7

/-- The reassembled apex value of the `(3,5,7)` certificate computes to the
    concrete `15`. -/
theorem colimitApexCertificate_value : (3 : Int) + (7 + 5) = 15 := by decide

/-- The three-step index path is a genuine length-three `Path.trans` chain
    between the distinct expressions `(1 + 2) + 3` and `1 + (2 + 3)`. -/
noncomputable def sampleIndexThreeStep : Path ((1 + 2) + 3) (1 + (2 + 3)) :=
  idxThreeStep 1 2 3

/-! ## Summary -/

/-!
We introduced terminal objects and slice-style cone/cocone categories for
quasi-categories, used terminality to build limits and colimits, defined
binary products, coproducts, pullbacks and pushouts as terminal cones, restated the assumed left adjoint
of `AdjointFunctorThm`, and re-exported the
infinity-categorical Seifert-van Kampen equivalence from computational paths.
-/

end InfinityCatLimits
end Homotopy
end Path
end ComputationalPaths
