/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.BaseData
import ComputationalPaths.Path.TypeTheory.DependentPath.Stages
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseValues

/-!
# Values

Every term has values at every stage.

* A value of a point of the base is data of it at all corners, in all later worlds (`Spots`).
* A value of a pair is a pair of values, and a point of a family has no data.
* A value of a point of the universe is a set for each corner, with bijections between them, and
  an element of such a point has an element at each corner.
* A value of a path is a value with twice as many corners.
* A value of a function is a relation between arguments and results, at all later stages.  So it
  takes values as arguments, and an inductive type can't contain it.  Therefore values have a
  *shape*, and the type of values is defined by recursion on the shape.

Main definitions:

* `ValShape`, `ValOf s c`, `Value c`: shapes, the values of one shape, and all values.
* `Value.res`: restriction along a map of stages.
* `Value.App`: the graph of a function value.  `Value.fn_ext`: it determines the value.
* `Value.Flat`: over two copies of each corner, the data do not depend on the copy.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-- The shapes of values. -/
inductive ValShape where
  /-- A point of a family. -/
  | star
  /-- A point of the base. -/
  | dots
  /-- A pair. -/
  | pair (s t : ValShape)
  /-- A path. -/
  | path (s : ValShape)
  /-- A function. -/
  | fn (s t : ValShape)
  /-- A point of the universe. -/
  | uni
  /-- An element of a point of the universe. -/
  | elt
  /-- A natural number. -/
  | num

/-- Sets at all corners of a stage, with bijections between them: the data of a point of the
universe. -/
abbrev SetsAt (c : Stage S) : Type (max (u + 1) 2) :=
  Corners (meanings.{u, max u 1} S X.rel) c.world c.corners

/-- The values of the shape `s` at a stage. -/
def ValOf : ValShape → Stage S → Type (max (u + 1) 2)
  | .star, _ => PUnit
  | .dots, c => ULift.{max (u + 1) 2} (Spots c.world c.corners)
  | .pair s t, c => ValOf s c × ValOf t c
  | .path s, c => ValOf s c.sq
  | .fn s t, c => ∀ c' : Stage S, Map c' c → Tm S → ValOf s c' → ValOf t c' → Prop
  | .uni, c => SetsAt c
  | .elt, c => EltVal.{u, max u 1} c.world c.corners
  | .num, _ => ULift.{max (u + 1) 2} Nat

namespace ValOf

/-- Restriction of values. -/
noncomputable def res : (s : ValShape) → {c c' : Stage S} → ValOf s c → Map c' c → ValOf s c'
  | .star, _, _, _, _ => ⟨⟩
  | .dots, _, _, D, ρ => ⟨(D.down.res ρ.map).along ρ.fn⟩
  | .pair s t, _, _, x, ρ => (res s x.1 ρ, res t x.2 ρ)
  | .path s, _, _, z, ρ => res s (c := Stage.sq _) z ρ.sq
  | .fn _ _, _, _, φ, ρ => fun c'' τ t v w => φ c'' (ρ.comp τ) t v w
  | .uni, _, _, C, ρ => Corners.along ρ.fn (Corners.res ρ.map C)
  | .elt, _, _, x, ρ => EltVal.res x ρ.map ρ.fn
  | .num, _, _, n, _ => n

theorem res_id : ∀ (s : ValShape) {c : Stage S} (x : ValOf s c), x.res s (.id c) = x
  | .star, _, _ => rfl
  | .dots, _, D => congrArg ULift.up D.down.res_id
  | .pair s t, _, x => Prod.ext (res_id s x.1) (res_id t x.2)
  | .path s, _, z => res_id s (c := Stage.sq _) z
  | .fn _ _, _, _ => rfl
  | .uni, _, C => Corners.res_id C
  | .elt, _, _ => rfl
  | .num, _, _ => rfl

theorem res_res : ∀ (s : ValShape) {c c' c'' : Stage S} (x : ValOf s c) (ρ : Map c' c)
    (τ : Map c'' c'),
    (x.res s ρ).res s τ = x.res s (ρ.comp τ)
  | .star, _, _, _, _, _, _ => rfl
  | .dots, _, _, _, D, ρ, τ =>
      congrArg (fun D => ULift.up (Corners.along (ρ.fn ∘ τ.fn) D)) (D.down.res_res ρ.map τ.map)
  | .pair s t, _, _, _, x, ρ, τ => Prod.ext (res_res s x.1 ρ τ) (res_res t x.2 ρ τ)
  | .path s, _, _, _, z, ρ, τ => res_res s (c := Stage.sq _) z ρ.sq τ.sq
  | .fn _ _, _, _, _, φ, ρ, τ => by
      funext c₃ υ t v w; exact congrArg (φ c₃ · t v w) (Map.assoc ρ τ υ).symm
  | .uni, _, _, _, C, ρ, τ =>
      congrArg (Corners.along (ρ.fn ∘ τ.fn)) (Corners.res_res ρ.map τ.map C)
  | .elt, _, _, _, x, ρ, τ => by
      funext Δ θ k; exact congrArg (x Δ · (ρ.fn (τ.fn k))) (World.Hom.assoc ρ.map τ.map θ).symm
  | .num, _, _, _, _, _, _ => rfl

/-- The data of a value over two copies of the corners do not depend on the copy.  For a function
this says that it sends such arguments to such results.  Values of paths and of elements have no
condition. -/
def Flat : (s : ValShape) → {c : Stage S} → ValOf s c.sq → Prop
  | .star, _, _ => True
  | .dots, c, D => D.down.along (fun k : c.corners × Bool => (k.1, false)) = D.down
  | .pair s t, _, x => Flat s x.1 ∧ Flat t x.2
  | .path _, _, _ => True
  | .fn s t, c, φ => ∀ (c' : Stage S) (f : Map c'.sq c.sq) (σ : Map c' c),
      c.pr.comp f = σ.comp c'.pr → ∀ (a : Tm S) (v : ValOf s c'.sq) (w : ValOf t c'.sq),
        Flat s v → φ c'.sq f a v w → Flat t w
  | .uni, c, C => Corners.along (fun k : c.corners × Bool => (k.1, false)) C = C
  | .elt, _, _ => True
  | .num, _, _ => True

theorem Flat.res : ∀ (s : ValShape) {c c' : Stage S} {x : ValOf s c.sq}, x.Flat s →
    ∀ (f : Map c'.sq c.sq) (σ : Map c' c), c.pr.comp f = σ.comp c'.pr → (x.res s f).Flat s
  | .star, _, _, _, _, _, _, _ => trivial
  | .dots, c, c', D, H, f, σ, e => by
      have ef : ∀ k, (f.fn k).1 = σ.fn k.1 := fun k => congrFun (congrArg Map.fn e) k
      change ((D.down.res f.map).along f.fn).along _ = (D.down.res f.map).along f.fn
      have H' : D.down.along (fun k : c.corners × Bool => (k.1, false)) = D.down := H
      have h₂ := congrArg (fun D : Spots c.world (c.corners × Bool) => (D.res f.map).along f.fn) H'
      refine Eq.trans (Eq.trans (congrArg
        (fun D : Spots c.world (c.corners × Bool) => ((D.res f.map).along f.fn).along
        (fun k : c'.corners × Bool => (k.1, false))) H'.symm) ?_) h₂
      refine congrArg (Corners.along · (D.down.res f.map)) (funext fun k => ?_)
      exact Prod.ext ((ef _).trans (ef k).symm) rfl
  | .pair s t, _, _, _, H, f, σ, e => ⟨Flat.res s H.1 f σ e, Flat.res t H.2 f σ e⟩
  | .path _, _, _, _, _, _, _, _ => trivial
  | .fn _ _, _, _, φ, H, f, σ, e => fun c'' g τ h a v w hv hw =>
      H c'' (f.comp g) (σ.comp τ) (by
        rw [← Map.assoc, e, Map.assoc, h, Map.assoc]) a v w hv hw
  | .uni, c, c', C, H, f, σ, e => by
      have ef : ∀ k, (f.fn k).1 = σ.fn k.1 := fun k => congrFun (congrArg Map.fn e) k
      change Corners.along _ (Corners.along f.fn (Corners.res f.map C)) =
        Corners.along f.fn (Corners.res f.map C)
      have H' : Corners.along (fun k : c.corners × Bool => (k.1, false)) C = C := H
      have h₂ := congrArg (fun C : SetsAt c.sq => Corners.along f.fn (Corners.res f.map C)) H'
      refine Eq.trans (Eq.trans (congrArg (fun C : SetsAt c.sq => Corners.along
        (fun k : c'.corners × Bool => (k.1, false)) (Corners.along f.fn (Corners.res f.map C)))
          H'.symm) ?_) h₂
      refine congrArg (Corners.along · (Corners.res f.map C)) (funext fun k => ?_)
      exact Prod.ext ((ef _).trans (ef k).symm) rfl
  | .elt, _, _, _, _, _, _, _ => trivial
  | .num, _, _, _, _, _, _, _ => trivial

end ValOf

/-- The raw values at a stage. -/
@[ext] structure Value (c : Stage S) where
  /-- The shape. -/
  shape : ValShape
  /-- The data. -/
  val : ValOf shape c

namespace Value

/-- The value of a point of a family. -/
def star : Value c := ⟨.star, ⟨⟩⟩

/-- A value of a point of the base. -/
def dots (D : Spots c.world c.corners) : Value c := ⟨.dots, ⟨D⟩⟩

/-- A value of a pair. -/
def pair (x y : Value c) : Value c := ⟨.pair x.shape y.shape, (x.val, y.val)⟩

/-- A value of a path. -/
def path (z : Value c.sq) : Value c := ⟨.path z.shape, z.val⟩

/-- The value of a function with the graph `R`. -/
def fn (s t : ValShape) (R : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c' → Prop) :
    Value c :=
  ⟨.fn s t, fun c' ρ a v w => R c' ρ a ⟨s, v⟩ ⟨t, w⟩⟩

/-- A value of a point of the universe. -/
def uni (C : SetsAt c) : Value c := ⟨.uni, C⟩

/-- A value of an element of a point of the universe. -/
def elt (x : EltVal.{u, max u 1} c.world c.corners) : Value c := ⟨.elt, x⟩

/-- The value of a natural number. -/
def num (n : Nat) : Value c := ⟨.num, ⟨n⟩⟩

theorem num.inj {m n : Nat} (h : (num m : Value c) = num n) : m = n := by
  have := eq_of_heq (Value.mk.inj h).2
  exact congrArg ULift.down this

theorem uni.inj {C C' : SetsAt c} (h : uni C = uni C') : C = C' := by cases h; rfl

theorem elt.inj {x x' : EltVal.{u, max u 1} c.world c.corners} (h : elt x = elt x') :
    x = x' := by cases h; rfl

theorem dots.inj {D D' : Spots c.world c.corners} (h : dots D = dots D') : D = D' := by
  cases h; rfl

theorem pair.inj {x y x' y' : Value c} (h : pair x y = pair x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  obtain ⟨s', x'⟩ := x'
  obtain ⟨t', y'⟩ := y'
  cases h; exact ⟨rfl, rfl⟩

theorem path.inj {z z' : Value c.sq} (h : path z = path z') : z = z' := by
  obtain ⟨s, z⟩ := z
  obtain ⟨s', z'⟩ := z'
  cases h; rfl

/-- A value of the shape of a point is given by data. -/
theorem eq_dots {x : Value c} (h : x.shape = .dots) : ∃ D, x = dots D := by
  obtain ⟨s, x⟩ := x; subst h; exact ⟨x.down, rfl⟩

theorem eq_star {x : Value c} (h : x.shape = .star) : x = star := by
  obtain ⟨s, x⟩ := x; subst h; rfl

theorem eq_pair {x : Value c} {s t : ValShape} (h : x.shape = .pair s t) :
    ∃ y z : Value c, y.shape = s ∧ z.shape = t ∧ x = pair y z := by
  obtain ⟨s, x⟩ := x; subst h; exact ⟨⟨_, x.1⟩, ⟨_, x.2⟩, rfl, rfl, rfl⟩

theorem eq_path {x : Value c} {s : ValShape} (h : x.shape = .path s) :
    ∃ z : Value c.sq, z.shape = s ∧ x = path z := by
  obtain ⟨s, x⟩ := x; subst h; exact ⟨⟨_, x⟩, rfl, rfl⟩

/-- Restriction of values. -/
noncomputable def res (x : Value c) (ρ : Map c' c) : Value c' := ⟨x.shape, x.val.res _ ρ⟩

theorem res_shape (x : Value c) (ρ : Map c' c) : (x.res ρ).shape = x.shape := rfl

theorem res_id (x : Value c) : x.res (.id c) = x := congrArg (Value.mk _) (ValOf.res_id _ _)

theorem res_res (x : Value c) (ρ : Map c' c) (τ : Map c'' c') :
    (x.res ρ).res τ = x.res (ρ.comp τ) := congrArg (Value.mk _) (ValOf.res_res _ _ _ _)

theorem res_star (ρ : Map c' c) : (star : Value c).res ρ = star := rfl

theorem res_dots (D : Spots c.world c.corners) (ρ : Map c' c) :
    (dots D).res ρ = dots ((D.res ρ.map).along ρ.fn) := rfl

theorem res_pair (x y : Value c) (ρ : Map c' c) : (pair x y).res ρ = pair (x.res ρ) (y.res ρ) := rfl

theorem res_path (z : Value c.sq) (ρ : Map c' c) : (path z).res ρ = path (z.res ρ.sq) := rfl

theorem res_pair_inj {x y : Value c} {x' y' : Value c'} {ρ : Map c'' c} {ρ' : Map c'' c'}
    (h : (pair x y).res ρ = (pair x' y').res ρ') : x.res ρ = x'.res ρ' ∧ y.res ρ = y'.res ρ' :=
  pair.inj (x := x.res ρ) (y := y.res ρ) (x' := x'.res ρ') (y' := y'.res ρ') h

theorem res_pair_inj' {x y : Value c} {x' y' : Value c'} {ρ : Map c' c}
    (h : (pair x y).res ρ = pair x' y') : x.res ρ = x' ∧ y.res ρ = y' :=
  pair.inj (x := x.res ρ) (y := y.res ρ) h

theorem res_pair_eq {x y : Value c} {x' y' : Value c'} {ρ : Map c' c} (h : x.res ρ = x')
    (h' : y.res ρ = y') : (pair x y).res ρ = pair x' y' := congrArg₂ pair h h'

theorem res_path_inj {z : Value c.sq} {z' : Value c'.sq} {ρ : Map c'' c} {ρ' : Map c'' c'}
    (h : (path z).res ρ = (path z').res ρ') : z.res ρ.sq = z'.res ρ'.sq :=
  path.inj (z := z.res ρ.sq) (z' := z'.res ρ'.sq) h

theorem res_dots_part {K : Type} [Nonempty K] (i : K → c.corners)
    (D : Spots c.world c.corners) :
    (dots D).res (c.part i) = (dots (D.along i) : Value (c.on K)) :=
  congrArg (fun D : Spots c.world c.corners => (dots (Corners.along i D) : Value (c.on K))) D.res_id

theorem res_dots_side (e : Bool) (D : Spots c.world (c.corners × Bool)) :
    (dots D : Value c.sq).res (c.side e) = (dots (D.along fun k => (k, e)) : Value c) :=
  congrArg (fun D : Spots c.world (c.corners × Bool) =>
    (dots (D.along fun k => (k, e)) : Value c)) D.res_id

theorem res_uni (C : SetsAt c) (ρ : Map c' c) :
    (uni C).res ρ = uni ((C.res ρ.map).along ρ.fn) := rfl

theorem res_elt (x : EltVal.{u, max u 1} c.world c.corners) (ρ : Map c' c) :
    (elt x).res ρ = elt (x.res ρ.map ρ.fn) := rfl

theorem res_num (n : Nat) (ρ : Map c' c) : (num n : Value c).res ρ = num n := rfl

theorem res_uni_part {K : Type} [Nonempty K] (i : K → c.corners) (C : SetsAt c) :
    (uni C).res (c.part i) = (uni (Corners.along i C) : Value (c.on K)) :=
  congrArg (fun C : SetsAt c => (uni (Corners.along i C) : Value (c.on K))) (Corners.res_id C)

theorem res_uni_side (e : Bool) (C : SetsAt c.sq) :
    (uni C : Value c.sq).res (c.side e) = (uni (Corners.along (fun k => (k, e)) C) : Value c) :=
  congrArg (fun C : SetsAt c.sq => (uni (Corners.along (fun k => (k, e)) C) : Value c))
    (Corners.res_id C)

/-- The first component. -/
def fst : Value c → Value c
  | ⟨.pair s _, x⟩ => ⟨s, x.1⟩
  | _ => star

/-- The second component. -/
def snd : Value c → Value c
  | ⟨.pair _ t, x⟩ => ⟨t, x.2⟩
  | _ => star

theorem fst_pair (x y : Value c) : (pair x y).fst = x := rfl

theorem snd_pair (x y : Value c) : (pair x y).snd = y := rfl

theorem res_fst (ρ : Map c' c) (x : Value c) : x.fst.res ρ = (x.res ρ).fst := by
  obtain ⟨s, x⟩ := x; cases s <;> rfl

theorem res_snd (ρ : Map c' c) (x : Value c) : x.snd.res ρ = (x.res ρ).snd := by
  obtain ⟨s, x⟩ := x; cases s <;> rfl

/-! ## Functions -/

/-- The function `x` has the value `w` at the argument `a` with the value `v`, at a later stage. -/
def App : Value c → ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c' → Prop
  | ⟨.fn s t, φ⟩, c', ρ, a, v, w => ∃ v' w', v = ⟨s, v'⟩ ∧ w = ⟨t, w'⟩ ∧ φ c' ρ a v' w'
  | _, _, _, _, _, _ => False

theorem app_fn {s t : ValShape} {R : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c' → Prop}
    {ρ : Map c' c} {a : Tm S} {v w : Value c'} :
    (fn s t R).App c' ρ a v w ↔ v.shape = s ∧ w.shape = t ∧ R c' ρ a v w := by
  constructor
  · rintro ⟨v', w', rfl, rfl, h⟩; exact ⟨rfl, rfl, h⟩
  · obtain ⟨s', v⟩ := v
    obtain ⟨t', w⟩ := w
    rintro ⟨h, h', r⟩
    dsimp only at h h'
    subst h h'
    exact ⟨v, w, rfl, rfl, r⟩

theorem app_res {x : Value c} {σ : Map c' c} {ρ : Map c'' c'} {a : Tm S} {v w : Value c''} :
    (x.res σ).App c'' ρ a v w ↔ x.App c'' (σ.comp ρ) a v w := by
  obtain ⟨s, x⟩ := x; cases s <;> exact Iff.rfl

theorem App.shape {x : Value c} {ρ : Map c' c} {a : Tm S} {v w : Value c'}
    (h : x.App c' ρ a v w) : x.shape = .fn v.shape w.shape := by
  obtain ⟨s, x⟩ := x
  cases s with
  | fn s t => obtain ⟨v', w', rfl, rfl, -⟩ := h; rfl
  | _ => exact h.elim

/-- **A function is determined by its graph.** -/
theorem fn_ext {x y : Value c} {s t : ValShape} (hx : x.shape = .fn s t) (hy : y.shape = .fn s t)
    (h : ∀ (c' : Stage S) (ρ : Map c' c) (a : Tm S) (v w : Value c'),
      x.App c' ρ a v w ↔ y.App c' ρ a v w) : x = y := by
  obtain ⟨_, x⟩ := x
  obtain ⟨_, y⟩ := y
  dsimp only at hx hy
  subst hx hy
  refine congrArg _ ?_
  funext c' ρ a v w
  refine propext ⟨fun H => ?_, fun H => ?_⟩
  · obtain ⟨v', w', e, e', H'⟩ := (h c' ρ a ⟨_, v⟩ ⟨_, w⟩).1 ⟨v, w, rfl, rfl, H⟩
    cases e; cases e'; exact H'
  · obtain ⟨v', w', e, e', H'⟩ := (h c' ρ a ⟨_, v⟩ ⟨_, w⟩).2 ⟨v, w, rfl, rfl, H⟩
    cases e; cases e'; exact H'

/-! ## Flat values -/

/-- The data of a value over two copies of the corners do not depend on the copy. -/
def Flat (x : Value c.sq) : Prop := x.val.Flat

theorem Flat.star : (star : Value c.sq).Flat := trivial

theorem Flat.path (z : Value c.sq.sq) : (path z : Value c.sq).Flat := trivial

theorem flat_dots {D : Spots c.world (c.corners × Bool)} : (dots D : Value c.sq).Flat ↔
    D.along (fun k => (k.1, false)) = D := Iff.rfl

theorem flat_uni {C : SetsAt c.sq} : (uni C : Value c.sq).Flat ↔
    Corners.along (fun k : c.corners × Bool => (k.1, false)) C = C := Iff.rfl

theorem Flat.elt (x : EltVal.{u, max u 1} c.sq.world c.sq.corners) :
    (elt x : Value c.sq).Flat := trivial

theorem Flat.num (n : Nat) : (num n : Value c.sq).Flat := trivial

theorem flat_pair {x y : Value c.sq} : (pair x y).Flat ↔ x.Flat ∧ y.Flat := Iff.rfl

theorem flat_fn {x : Value c.sq} {s t : ValShape} (h : x.shape = .fn s t) : x.Flat ↔
    ∀ (c' : Stage S) (f : Map c'.sq c.sq) (σ : Map c' c), c.pr.comp f = σ.comp c'.pr →
      ∀ (a : Tm S) (v w : Value c'.sq), v.Flat → x.App c'.sq f a v w → w.Flat := by
  obtain ⟨_, x⟩ := x
  dsimp only at h
  subst h
  constructor
  · rintro H c' f σ e a _ _ hv ⟨v, w, rfl, rfl, h⟩; exact H c' f σ e a v w hv h
  · intro H c' f σ e a v w hv h; exact H c' f σ e a ⟨_, v⟩ ⟨_, w⟩ hv ⟨v, w, rfl, rfl, h⟩

theorem Flat.res {x : Value c.sq} (H : x.Flat) {f : Map c'.sq c.sq} {σ : Map c' c}
    (e : c.pr.comp f = σ.comp c'.pr) : (x.res f).Flat := ValOf.Flat.res _ H f σ e

theorem Flat.res_sq {x : Value c.sq} (H : x.Flat) (ρ : Map c' c) : (x.res ρ.sq).Flat :=
  H.res (Stage.pr_comp ρ)

end Value

end ComputationalPaths.DependentPath
