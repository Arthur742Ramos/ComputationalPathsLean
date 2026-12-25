/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Codes

/-!
# Values from their parts

Raw values are determined by smaller parts, and they can be put together from them.

* `Stage.part i`: the map of stages that keeps the world and restricts the corners along `i`.
* `Value.cover_ext`, `Value.glue`: values over the two parts of a cover of the corners.
* `Value.box_ext`: a value over a square is determined by three sides.
* `Value.lift_ext`: over `Δ.path a`, a value is determined by its end and by its restrictions to
  single corners.
* `StdExt x y`: `y` extends `x` from one side to both, and all data in it are constant.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-! ## Restriction to some corners -/

namespace Stage

/-- The same world with other corners. -/
abbrev on (c : Stage S) (K : Type) [Nonempty K] : Stage S := ⟨c.world, K, inferInstance⟩

/-- Restrict the corners along `i`. -/
def part {K : Type} [Nonempty K] (c : Stage S) (i : K → c.corners) : Map (c.on K) c := ⟨.id _, i⟩

variable {K L : Type} [Nonempty K] [Nonempty L]

theorem part_sq (i : K → c.corners) : (c.part i).sq = c.sq.part (Prod.map i _root_.id) := rfl

theorem part_part (i : K → c.corners) (j : L → K) :
    (c.part i).comp ((c.on K).part j) = c.part (i ∘ j) := rfl

theorem part_comp (i : K → c.corners) (ρ : Map c' c) (j : L → c'.corners) (k : L → K)
    (h : i ∘ k = ρ.fn ∘ j) :
    (c.part i).comp (⟨ρ.map, k⟩ : Map (c'.on L) (c.on K)) = ρ.comp (c'.part j) :=
  Map.ext (World.Hom.comp_id _).symm h

theorem side_eq (e : Bool) : c.side e = c.sq.part fun k => (k, e) := rfl

theorem pr_eq : c.pr = c.part Prod.fst := rfl

end Stage

namespace Value

theorem res_dots_part {K : Type} [Nonempty K] (i : K → c.corners)
    (D : Dots c.world c.corners) :
    (dots D).res (c.part i) = (dots (D.along i) : Value (c.on K)) :=
  congrArg (fun D : Dots c.world c.corners => (dots (Dots.along i D) : Value (c.on K))) D.res_id

/-! ## Covers -/

/-- **A value over a cover is determined by its two parts.** -/
theorem cover_ext (x : Value c) : ∀ {U U' W : Type} [Nonempty U] [Nonempty U']
    {i : U → c.corners} {j : U' → c.corners} {a : W → U} {b : W → U'}, CornerCover i j a b →
    ∀ {y : Value c}, x.res (c.part i) = y.res (c.part i) → x.res (c.part j) = y.res (c.part j) →
      x = y := by
  induction x with
  | star => intro U U' W _ _ i j a b _ y h _; cases y <;> first | rfl | cases h
  | dots D =>
      intro U U' W _ _ i j a b C y h h'
      cases y with
      | dots D' =>
          rw [res_dots_part, res_dots_part] at h h'
          exact congrArg dots (C.dots_ext (Value.dots.inj h) (Value.dots.inj h'))
      | _ => cases h
  | pair x x' ih ih' =>
      intro U U' W _ _ i j a b C y h h'
      cases y with
      | pair y y' =>
          exact congrArg₂ pair (ih C (Value.pair.inj h).1 (Value.pair.inj h').1)
            (ih' C (Value.pair.inj h).2 (Value.pair.inj h').2)
      | _ => cases h
  | path z ih =>
      intro U U' W _ _ i j a b C y h h'
      cases y with
      | path y => exact congrArg path (ih (C.prod Bool) (Value.path.inj h) (Value.path.inj h'))
      | _ => cases h

private theorem glue_aux (x : Value c) : ∀ {K U' W : Type} [Nonempty K] [Nonempty U'] [Nonempty W]
    {i : c.corners → K} {j : U' → K} {a : W → c.corners} {b : W → U'}, CornerCover i j a b →
    ∀ {y : Value (c.on U')}, x.res (c.part a) = y.res ((c.on U').part b) →
      ∃ z : Value (c.on K), z.res ((c.on K).part i) = x ∧ z.res ((c.on K).part j) = y := by
  induction x with
  | star => intro K U' W _ _ _ i j a b _ y h; cases y <;> first | exact ⟨star, rfl, rfl⟩ | cases h
  | dots D =>
      intro K U' W _ _ _ i j a b C y h
      cases y with
      | dots D' =>
          rw [res_dots_part, res_dots_part] at h
          obtain ⟨E, e, e'⟩ := Dots.glue C D D' (Value.dots.inj h)
          refine ⟨dots E, ?_, ?_⟩
          · rw [res_dots_part, e]
          · rw [res_dots_part, e']
      | _ => cases h
  | pair x x' ih ih' =>
      intro K U' W _ _ _ i j a b C y h
      cases y with
      | pair y y' =>
          obtain ⟨z, e₁, e₂⟩ := ih C (Value.pair.inj h).1
          obtain ⟨z', e₁', e₂'⟩ := ih' C (Value.pair.inj h).2
          exact ⟨pair z z', congrArg₂ pair e₁ e₁', congrArg₂ pair e₂ e₂'⟩
      | _ => cases h
  | path z ih =>
      intro K U' W _ _ _ i j a b C y h
      cases y with
      | path y =>
          obtain ⟨z, e₁, e₂⟩ := ih (C.prod Bool) (Value.path.inj h)
          exact ⟨path z, congrArg path e₁, congrArg path e₂⟩
      | _ => cases h

/-- **Values over the two parts of a cover come from a value if they agree on the common part.** -/
theorem glue {U U' W : Type} [Nonempty U] [Nonempty U'] [Nonempty W] {i : U → c.corners}
    {j : U' → c.corners} {a : W → U} {b : W → U'} (C : CornerCover i j a b) {x : Value (c.on U)}
    {y : Value (c.on U')} (h : x.res ((c.on U).part a) = y.res ((c.on U').part b)) :
    ∃ z : Value c, z.res (c.part i) = x ∧ z.res (c.part j) = y := glue_aux x C h

end Value

/-! ## Squares -/

/-- Three corners of a square: all but the start of the second side. -/
inductive Three | mid | «end» | far

instance : Nonempty Three := ⟨.mid⟩

namespace Three

/-- The first side of the square, at one end `e` of the first direction. -/
def one : Bool → Three
  | false => .mid
  | true => .end

/-- The side at the end of the second direction. -/
def two (e : Bool) (x : Bool) : Three := if x = e then .end else .far

/-- Where the three corners are. -/
def at₂ (e : Bool) : Three → Bool × Bool
  | .mid => (e, false)
  | .end => (e, true)
  | .far => (!e, true)

end Three

section Squares

variable {K : Type} [Nonempty K]

/-- Two sides of a square cover three of its corners. -/
theorem cover_three (e : Bool) : CornerCover (Prod.map (_root_.id : K → K) Three.one)
    (Prod.map _root_.id (Three.two e)) (fun k => (k, true)) (fun k => (k, e)) where
  nonempty := inferInstance
  comm k := by simp [Three.one, Three.two]
  pull := by
    rintro ⟨k, x⟩ ⟨l, y⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    refine ⟨k, ?_⟩
    cases x <;> cases y <;> cases e <;> simp_all [Three.one, Three.two]
  inj := by
    rintro ⟨k, x⟩ ⟨l, y⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    cases x <;> cases y <;> simp_all [Three.one]
  inj' := by
    rintro ⟨k, x⟩ ⟨l, y⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    cases x <;> cases y <;> cases e <;> simp_all [Three.two]
  cover := by
    rintro ⟨k, x⟩
    cases x
    · exact .inl ⟨(k, false), rfl⟩
    · exact .inl ⟨(k, true), rfl⟩
    · exact .inr ⟨(k, !e), by cases e <;> rfl⟩

/-- Three corners and the last side cover a square. -/
theorem cover_square (e : Bool) : CornerCover (K := (K × Bool) × Bool)
    (fun x : K × Three => ((x.1, (Three.at₂ e x.2).1), (Three.at₂ e x.2).2))
    (fun x : K × Bool => (x, false)) (fun k => (k, Three.mid)) (fun k => (k, e)) where
  nonempty := inferInstance
  comm k := rfl
  pull := by
    rintro ⟨k, x⟩ ⟨l, y⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h⟩, h'⟩ := h
    refine ⟨k, ?_⟩
    cases x <;> cases y <;> cases e <;> simp_all [Three.at₂]
  inj := by
    rintro ⟨k, x⟩ ⟨l, y⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h⟩, h'⟩ := h
    cases x <;> cases y <;> cases e <;> simp_all [Three.at₂]
  inj' := by rintro x y h; exact congrArg Prod.fst h
  cover := by
    rintro ⟨⟨k, x⟩, y⟩
    cases y
    · exact .inr ⟨(k, x), rfl⟩
    · by_cases h : x = e
      · exact .inl ⟨(k, .end), by simp [Three.at₂, h]⟩
      · exact .inl ⟨(k, .far), by cases x <;> cases e <;> simp_all [Three.at₂]⟩

end Squares

/-- The side of a square at the end `e` of the first direction. -/
def Stage.first (c : Stage S) (e : Bool) : Map c.sq c.sq.sq := (c.side e).sq

/-- Three corners of a square. -/
def Stage.corner (c : Stage S) (e : Bool) : Map (c.on (c.corners × Three)) c.sq.sq :=
  ⟨.id _, fun x => ((x.1, (Three.at₂ e x.2).1), (Three.at₂ e x.2).2)⟩

theorem Stage.corner_one (c : Stage S) (e : Bool) : (c.corner e).comp
    ((c.on (c.corners × Three)).part (Prod.map _root_.id Three.one)) = c.first e := by
  refine Map.ext rfl (funext ?_)
  rintro ⟨k, _ | _⟩ <;> rfl

theorem Stage.corner_two (c : Stage S) (e : Bool) : (c.corner e).comp
    ((c.on (c.corners × Three)).part (Prod.map _root_.id (Three.two e))) = c.sq.side true := by
  refine Map.ext rfl (funext ?_)
  rintro ⟨k, x⟩
  cases x <;> cases e <;> rfl

namespace Value

/-- **A value over a square is determined by three sides.** -/
theorem box_ext {x y : Value c.sq.sq} (e : Bool) (h : x.res (c.first e) = y.res (c.first e))
    (h₀ : x.res (c.sq.side false) = y.res (c.sq.side false))
    (h₁ : x.res (c.sq.side true) = y.res (c.sq.side true)) : x = y := by
  refine cover_ext x (cover_square e) ?_ h₀
  refine cover_ext _ (cover_three (K := c.corners) e) ?_ ?_
  · have := c.corner_one e
    rw [res_res, res_res]; exact (congrArg x.res this).trans (h.trans (congrArg y.res this).symm)
  · have := c.corner_two e
    rw [res_res, res_res]; exact (congrArg x.res this).trans (h₁.trans (congrArg y.res this).symm)

/-! ## Lifts along a path -/

section Path

variable {A : Ty S} {a b p : Tm S}

/-- A value is determined by its restriction along a map that loses nothing, and by its restrictions
to single corners. -/
theorem ext_equiv {c₁ : Stage S} (x : Value c₁) : ∀ {c : Stage S} (ρ : Map c c₁),
    ρ.map.IsEquiv → Function.Surjective ρ.fn → ∀ {y : Value c₁}, x.res ρ = y.res ρ →
      (∀ k, x.res (c₁.part fun _ : Unit => k) = y.res (c₁.part fun _ => k)) → x = y := by
  induction x with
  | star => intro c ρ _ _ y h _; cases y <;> first | rfl | cases h
  | dots D =>
      intro c ρ H s y h h'
      cases y with
      | dots D' =>
          have h := Value.dots.inj h
          refine congrArg dots (Dots.lift_unique H ?_ fun k => ?_)
          · refine Dots.ext_surj s h
          · have := h' k
            rw [res_dots_part, res_dots_part] at this
            exact Value.dots.inj this
      | _ => cases h
  | pair x x' ih ih' =>
      intro c ρ H s y h h'
      cases y with
      | pair y y' =>
          exact congrArg₂ pair (ih ρ H s (Value.pair.inj h).1 fun k => (Value.pair.inj (h' k)).1)
            (ih' ρ H s (Value.pair.inj h).2 fun k => (Value.pair.inj (h' k)).2)
      | _ => cases h
  | path z ih =>
      intro c ρ H s y h h'
      cases y with
      | path y =>
          refine congrArg path (ih ρ.sq H (s.prodMap Function.surjective_id) (Value.path.inj h) ?_)
          rintro ⟨k, e⟩
          have := congrArg (fun x => x.res ((Stage.on _ Unit).side e)) (Value.path.inj (h' k))
          simp only [res_res] at this
          exact this
      | _ => cases h

/-- **Over `Δ.path a`, a value is determined by its end and its restrictions to single corners.** -/
theorem lift_ext (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) {x y : Value (c.path h)}
    (H : x.res (c.at h hp) = y.res (c.at h hp))
    (H' : ∀ k, x.res ((c.path h).part fun _ : Unit => k) = y.res ((c.path h).part fun _ => k)) :
    x = y :=
  ext_equiv x (c.at h hp) (.at h hp) Function.surjective_id H H'

end Path

end Value

/-! ## Extensions -/

/-- `y` extends `x` from one side to both, and its data are constant.  For values of paths there is
no condition, because they have only one extension. -/
inductive StdExt : Value c → Value c.sq → Prop
  | star : StdExt .star .star
  | path (z : Value c.sq) (z' : Value c.sq.sq) : StdExt (.path z) (.path z')
  | dots (D : Dots c.world c.corners) : StdExt (.dots D) (.dots (D.along Prod.fst))
  | pair {x y : Value c} {x' y' : Value c.sq} (H : StdExt x x') (H' : StdExt y y') :
      StdExt (.pair x y) (.pair x' y')

end ComputationalPaths.DependentPath
