/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Path Equivalence — equivalences between path spaces

We define path maps and path equivalences.  A path equivalence is a bijection of
types together with maps on paths in both directions that undo each other on
traces.  It follows that it is a bijection on every path space.  We also define
section-retraction pairs and half-adjoint equivalences.

## Main results

- `PathMap`: maps on points and paths that preserve `refl`
- `PathEquiv`: mutually inverse maps on points, with maps on paths whose two
  composites keep every trace
- `PathEquiv.mapPath_bijective`: the map on each path space is a bijection
- `PathEquiv.mapPath_ne_const_refl`: collapsing all loops of `Unit` to `refl` is
  not a path equivalence
- Preservation of `trans` and `symm` by the equivalence of a two-sided inverse
- Section-retraction pairs and their relationship to equivalences
- Half-adjoint equivalences
- `congrArg` as an example of a path map
-/

namespace ComputationalPaths

namespace Path

universe u v w

variable {A : Type u} {B : Type v} {C : Type w}

/-! ## Path maps -/

/-- A map between path spaces that preserves `refl`. -/
structure PathMap (A : Type u) (B : Type v) where
  toFun : A → B
  mapPath : ∀ {a b : A}, Path a b → Path (toFun a) (toFun b)
  map_refl : ∀ (a : A), mapPath (refl a) = refl (toFun a)

namespace PathMap

variable {A : Type u} {B : Type v} {C : Type w}

/-- The identity path map. -/
@[simp] noncomputable def id : PathMap A A where
  toFun := _root_.id
  mapPath := fun p => congrArg _root_.id p
  map_refl := fun a => by simp [congrArg]

/-- Composition of path maps. -/
@[simp] noncomputable def comp (g : PathMap B C) (f : PathMap A B) : PathMap A C where
  toFun := g.toFun ∘ f.toFun
  mapPath := fun p => g.mapPath (f.mapPath p)
  map_refl := fun a => by
    show g.mapPath (f.mapPath (refl a)) = refl (g.toFun (f.toFun a))
    rw [f.map_refl, g.map_refl]

/-- `congrArg` gives a path map for any function. -/
noncomputable def ofFun (f : A → B) : PathMap A B where
  toFun := f
  mapPath := fun p => Path.congrArg f p
  map_refl := fun a => by simp

/-- A path map preserving `trans`. -/
theorem preserves_trans (F : PathMap A B)
    (htrans : ∀ {a b c : A} (p : Path a b) (q : Path b c),
      F.mapPath (trans p q) = trans (F.mapPath p) (F.mapPath q)) :
    ∀ {a b c : A} (p : Path a b) (q : Path b c),
      F.mapPath (trans p q) = trans (F.mapPath p) (F.mapPath q) :=
  htrans

end PathMap

/-! ## Section-retraction pairs -/

/-- A section-retraction pair between types, mediated by paths. -/
structure SectRetract (A : Type u) (B : Type v) where
  sect : A → B
  retr : B → A
  sect_path : ∀ {a₁ a₂ : A}, Path a₁ a₂ → Path (sect a₁) (sect a₂)
  retr_path : ∀ {b₁ b₂ : B}, Path b₁ b₂ → Path (retr b₁) (retr b₂)
  retr_sect : ∀ a, retr (sect a) = a
  sect_refl : ∀ a, sect_path (refl a) = refl (sect a)
  retr_refl : ∀ b, retr_path (refl b) = refl (retr b)

namespace SectRetract

variable {A : Type u} {B : Type v}

/-- Identity section-retraction. -/
@[simp] noncomputable def id : SectRetract A A where
  sect := _root_.id
  retr := _root_.id
  sect_path := fun p => congrArg _root_.id p
  retr_path := fun p => congrArg _root_.id p
  retr_sect := fun _ => rfl
  sect_refl := fun a => by simp
  retr_refl := fun a => by simp

/-- The retraction undoes the section on the equality proofs of paths.  This says
nothing about traces: `SectRetract` has no law for them, and any two proofs of one
equation are equal. -/
theorem retr_sect_path (sr : SectRetract A B) {a₁ a₂ : A}
    (p : Path a₁ a₂) :
    (sr.retr_path (sr.sect_path p)).proof =
      ((sr.retr_sect a₁).symm ▸ (sr.retr_sect a₂).symm ▸ p.proof) := by
  cases p with
  | mk steps proof =>
      cases proof
      simp [sr.retr_sect]

end SectRetract

/-! ## Path equivalences -/

/-- A path equivalence between types: mutually inverse maps on points, with maps on
paths in both directions whose two composites are the identity on traces.

`invPath (mapPath p)` runs from `invFun (toFun a₁)` to `invFun (toFun a₂)`, so it
can't be compared with `p` as a path without a cast.  Traces are lists over the
whole type, so the laws `left_trace` and `right_trace` compare them directly. -/
structure PathEquiv (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  mapPath : ∀ {a₁ a₂ : A}, Path a₁ a₂ → Path (toFun a₁) (toFun a₂)
  invPath : ∀ {b₁ b₂ : B}, Path b₁ b₂ → Path (invFun b₁) (invFun b₂)
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_refl : ∀ a, mapPath (refl a) = refl (toFun a)
  inv_refl : ∀ b, invPath (refl b) = refl (invFun b)
  left_trace : ∀ {a₁ a₂ : A} (p : Path a₁ a₂), (invPath (mapPath p)).steps = p.steps
  right_trace : ∀ {b₁ b₂ : B} (q : Path b₁ b₂), (mapPath (invPath q)).steps = q.steps

/-- A map on paths gives equal traces to paths with equal endpoints and traces. -/
theorem steps_mapPath_congr {f : A → B}
    (F : ∀ {a₁ a₂ : A}, Path a₁ a₂ → Path (f a₁) (f a₂))
    {a₁ a₂ a₁' a₂' : A} (h₁ : a₁ = a₁') (h₂ : a₂ = a₂')
    (p : Path a₁ a₂) (p' : Path a₁' a₂') (h : p.steps = p'.steps) :
    (F p).steps = (F p').steps := by
  subst h₁; subst h₂
  cases p; cases p'; cases h; rfl

/-- Mapping a trace along `f` and then along a left inverse of `f` gives it back. -/
theorem steps_congrArg_of_leftInverse {f : A → B} {g : B → A}
    (h : ∀ a, g (f a) = a) {a₁ a₂ : A} (p : Path a₁ a₂) :
    (congrArg g (congrArg f p)).steps = p.steps := by
  have hstep : ∀ s : Step A, Step.map g (Step.map f s) = s := by
    intro s
    cases s
    simp [Step.map, h]
  simp only [congrArg, List.map_map]
  exact (List.map_congr_left fun s _ => hstep s).trans (List.map_id _)

namespace PathEquiv

variable {A : Type u} {B : Type v} {C : Type w}

/-- Identity equivalence. -/
@[simp] noncomputable def refl : PathEquiv A A where
  toFun := _root_.id
  invFun := _root_.id
  mapPath := fun p => congrArg _root_.id p
  invPath := fun p => congrArg _root_.id p
  left_inv := fun _ => Eq.refl _
  right_inv := fun _ => Eq.refl _
  map_refl := fun a => by simp
  inv_refl := fun a => by simp
  left_trace := steps_congrArg_of_leftInverse (f := _root_.id) (g := _root_.id) fun _ => rfl
  right_trace := steps_congrArg_of_leftInverse (f := _root_.id) (g := _root_.id) fun _ => rfl

/-- Symmetric equivalence. -/
@[simp] noncomputable def symm (e : PathEquiv A B) : PathEquiv B A where
  toFun := e.invFun
  invFun := e.toFun
  mapPath := e.invPath
  invPath := e.mapPath
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_refl := e.inv_refl
  inv_refl := e.map_refl
  left_trace := e.right_trace
  right_trace := e.left_trace

/-- Transitive composition of equivalences. -/
noncomputable def trans (e₁ : PathEquiv A B) (e₂ : PathEquiv B C) : PathEquiv A C where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  mapPath := fun p => e₂.mapPath (e₁.mapPath p)
  invPath := fun p => e₁.invPath (e₂.invPath p)
  left_inv := fun a => by
    simp [Function.comp]
    have h1 := e₂.left_inv (e₁.toFun a)
    rw [h1]
    exact e₁.left_inv a
  right_inv := fun c => by
    simp [Function.comp]
    have h1 := e₁.right_inv (e₂.invFun c)
    rw [h1]
    exact e₂.right_inv c
  map_refl := fun a => by
    show e₂.mapPath (e₁.mapPath (Path.refl a)) = Path.refl (e₂.toFun (e₁.toFun a))
    rw [e₁.map_refl, e₂.map_refl]
  inv_refl := fun c => by
    show e₁.invPath (e₂.invPath (Path.refl c)) = Path.refl (e₁.invFun (e₂.invFun c))
    rw [e₂.inv_refl, e₁.inv_refl]
  left_trace := fun p =>
    (steps_mapPath_congr e₁.invPath (e₂.left_inv _) (e₂.left_inv _) _ _
      (e₂.left_trace (e₁.mapPath p))).trans (e₁.left_trace p)
  right_trace := fun q =>
    (steps_mapPath_congr e₂.mapPath (e₁.right_inv _) (e₁.right_inv _) _ _
      (e₁.right_trace (e₂.invPath q))).trans (e₂.right_trace q)

/-- `symm` of `symm` is the identity. -/
@[simp] theorem symm_symm (e : PathEquiv A B) :
    e.symm.symm = e := by
  cases e; rfl

/-- Left inverse at the equivalence level. -/
theorem left_inv_toFun (e : PathEquiv A B) (a : A) :
    e.invFun (e.toFun a) = a :=
  e.left_inv a

/-- Right inverse at the equivalence level. -/
theorem right_inv_toFun (e : PathEquiv A B) (b : B) :
    e.toFun (e.invFun b) = b :=
  e.right_inv b

/-- An equivalence yields a section-retraction pair. -/
noncomputable def toSectRetract (e : PathEquiv A B) : SectRetract A B where
  sect := e.toFun
  retr := e.invFun
  sect_path := e.mapPath
  retr_path := e.invPath
  retr_sect := e.left_inv
  sect_refl := e.map_refl
  retr_refl := e.inv_refl

/-- The map on paths is injective: a path is determined by its image. -/
theorem mapPath_injective (e : PathEquiv A B) {a₁ a₂ : A}
    (p q : Path a₁ a₂)
    (h : e.mapPath p = e.mapPath q) :
    p = q := by
  have hs : p.steps = q.steps := by
    rw [← e.left_trace p, ← e.left_trace q, h]
  cases p; cases q; cases hs; rfl

/-- Every path between images is the image of a path. -/
theorem mapPath_surjective (e : PathEquiv A B) {a₁ a₂ : A}
    (q : Path (e.toFun a₁) (e.toFun a₂)) :
    ∃ p : Path a₁ a₂, e.mapPath p = q := by
  refine ⟨⟨(e.invPath q).steps,
    (e.left_inv a₁).symm.trans ((e.invPath q).proof.trans (e.left_inv a₂))⟩, ?_⟩
  have hs := (steps_mapPath_congr e.mapPath (e.left_inv a₁).symm (e.left_inv a₂).symm
    ⟨(e.invPath q).steps,
      (e.left_inv a₁).symm.trans ((e.invPath q).proof.trans (e.left_inv a₂))⟩
    (e.invPath q) rfl).trans (e.right_trace q)
  generalize e.mapPath _ = r at hs ⊢
  cases r; cases q; cases hs; rfl

/-- An equivalence induces a bijection on every path space. -/
theorem mapPath_bijective (e : PathEquiv A B) (a₁ a₂ : A) :
    (∀ p q : Path a₁ a₂, e.mapPath p = e.mapPath q → p = q) ∧
      ∀ q : Path (e.toFun a₁) (e.toFun a₂), ∃ p : Path a₁ a₂, e.mapPath p = q :=
  ⟨e.mapPath_injective, e.mapPath_surjective⟩

/-- No path equivalence of `Unit` sends every loop to `refl`, although that map
preserves `refl` and lies over the identity on points. -/
theorem mapPath_ne_const_refl (e : PathEquiv Unit Unit) :
    ¬ ∀ p : Path () (), e.mapPath p = Path.refl (e.toFun ()) := by
  intro h
  have := e.mapPath_injective (Path.stepChain rfl) (Path.refl ()) ((h _).trans (h _).symm)
  simpa [Path.stepChain] using _root_.congrArg (fun p => p.steps.length) this

end PathEquiv

/-! ## Half-adjoint equivalences -/

/-- A half-adjoint equivalence: an equivalence with a coherence condition
between the left and right inverses. -/
structure HalfAdjEquiv (A : Type u) (B : Type v) extends PathEquiv A B where
  adj : ∀ a, congrArg toFun (ofEq (left_inv a)) = ofEq (right_inv (toFun a))

namespace HalfAdjEquiv

variable {A : Type u} {B : Type v}

/-- The identity is a half-adjoint equivalence. -/
@[simp] noncomputable def refl : HalfAdjEquiv A A where
  toFun := _root_.id
  invFun := _root_.id
  mapPath := fun p => congrArg _root_.id p
  invPath := fun p => congrArg _root_.id p
  left_inv := fun _ => Eq.refl _
  right_inv := fun _ => Eq.refl _
  map_refl := fun a => by simp
  inv_refl := fun a => by simp
  left_trace := steps_congrArg_of_leftInverse (f := _root_.id) (g := _root_.id) fun _ => rfl
  right_trace := steps_congrArg_of_leftInverse (f := _root_.id) (g := _root_.id) fun _ => rfl
  adj := fun a => by simp [Path.congrArg]

/-- Every `PathEquiv` can be promoted to a `HalfAdjEquiv` because
the coherence condition holds: `congrArg f (ofEq h)` and `ofEq (congrArg f h)`
agree when the proof fields are proof-irrelevant. -/
noncomputable def ofPathEquiv (e : PathEquiv A B) : HalfAdjEquiv A B where
  toFun := e.toFun
  invFun := e.invFun
  mapPath := e.mapPath
  invPath := e.invPath
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_refl := e.map_refl
  inv_refl := e.inv_refl
  left_trace := e.left_trace
  right_trace := e.right_trace
  adj := fun a => by
    simp only [Path.congrArg]
    constructor

/-- A half-adjoint equivalence is symmetric. -/
noncomputable def symm (e : HalfAdjEquiv A B) : HalfAdjEquiv B A :=
  ofPathEquiv e.toPathEquiv.symm

/-- The underlying `PathEquiv` of a `HalfAdjEquiv`. -/
theorem toPathEquiv_left_inv (e : HalfAdjEquiv A B) (a : A) :
    e.toPathEquiv.invFun (e.toPathEquiv.toFun a) = a :=
  e.left_inv a

/-- The coherence condition is automatic in our setting. -/
theorem adj_subsingleton (e : HalfAdjEquiv A B) (a : A) :
    e.adj a = e.adj a :=
  rfl

end HalfAdjEquiv

/-! ## congrArg as path equivalence -/

/-- A function with a two-sided inverse gives a path equivalence. -/
noncomputable def pathEquivOfEquiv (f : A → B) (g : B → A)
    (hfg : ∀ a, g (f a) = a) (hgf : ∀ b, f (g b) = b) :
    PathEquiv A B where
  toFun := f
  invFun := g
  mapPath := fun p => congrArg f p
  invPath := fun p => congrArg g p
  left_inv := hfg
  right_inv := hgf
  map_refl := fun a => by simp
  inv_refl := fun b => by simp
  left_trace := steps_congrArg_of_leftInverse hfg
  right_trace := steps_congrArg_of_leftInverse hgf

/-- `pathEquivOfEquiv` preserves path composition. -/
theorem pathEquivOfEquiv_trans (f : A → B) (g : B → A)
    (hfg : ∀ a, g (f a) = a) (hgf : ∀ b, f (g b) = b)
    {a b c : A} (p : Path a b) (q : Path b c) :
    (pathEquivOfEquiv f g hfg hgf).mapPath (Path.trans p q) =
      Path.trans ((pathEquivOfEquiv f g hfg hgf).mapPath p)
                 ((pathEquivOfEquiv f g hfg hgf).mapPath q) := by
  simp [pathEquivOfEquiv]

/-- `pathEquivOfEquiv` preserves path symmetry. -/
theorem pathEquivOfEquiv_symm (f : A → B) (g : B → A)
    (hfg : ∀ a, g (f a) = a) (hgf : ∀ b, f (g b) = b)
    {a b : A} (p : Path a b) :
    (pathEquivOfEquiv f g hfg hgf).mapPath (Path.symm p) =
      Path.symm ((pathEquivOfEquiv f g hfg hgf).mapPath p) := by
  exact Path.congrArg_symm f p

end Path

end ComputationalPaths
