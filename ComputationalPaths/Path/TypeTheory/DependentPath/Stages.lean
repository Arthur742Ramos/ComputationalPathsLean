/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DotLift

/-!
# Stages

A *stage* is a world with a nonempty type of corners.  A value at a stage has data at all corners,
with arrows between them (`Dots.lean`), and it can be restricted along every map of stages.

* `Stage`, `Stage.Map`: stages and their maps.
* `Stage.sq`, `Stage.side`, `Stage.pr`: two copies of each corner, the start and the end of an
  arrow.
* `Stage.path`, `Stage.at`: one more end and one more path from a term, and the map that fills them
  in.
* `Stage.part`: some of the corners.  `Stage.tooth`: the two copies of one corner.
* `Stage.tri`, `Stage.bits`, `Stage.first`, `Stage.corner`: the maps between two, three and four
  copies of the corners.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph}

/-! ## Stages -/

/-- A world with a nonempty type of corners. -/
structure Stage (S : Families.{u} X.graph) where
  /-- The world. -/
  world : World S X.rel
  /-- The corners. -/
  corners : Type
  /-- There is a corner. -/
  ne : Nonempty corners

namespace Stage

attribute [instance] Stage.ne

/-- A map of stages. -/
@[ext] structure Map (c' c : Stage S) where
  /-- The map of worlds. -/
  map : World.Hom c'.world c.world
  /-- The function between the corners. -/
  fn : c'.corners → c.corners

variable {c c' c'' c''' : Stage S}

/-- A term over a map of stages. -/
abbrev Map.sub (ρ : Map c' c) : Nat → Tm S := ρ.map.sub

namespace Map

/-- The identity. -/
def id (c : Stage S) : Map c c := ⟨.id _, _root_.id⟩

/-- The composite of two maps of stages. -/
def comp (ρ : Map c' c) (τ : Map c'' c') : Map c'' c := ⟨ρ.map.comp τ.map, ρ.fn ∘ τ.fn⟩

theorem comp_id (ρ : Map c' c) : ρ.comp (.id c') = ρ := Map.ext (World.Hom.comp_id _) rfl

theorem id_comp (ρ : Map c' c) : (Map.id c).comp ρ = ρ := rfl

theorem assoc (ρ : Map c' c) (τ : Map c'' c') (υ : Map c''' c'') :
    (ρ.comp τ).comp υ = ρ.comp (τ.comp υ) := Map.ext (World.Hom.assoc _ _ _) rfl

theorem subst_comp {k : Kind} (t : Exp S k) (ρ : Map c' c) (τ : Map c'' c') :
    t.subst (ρ.comp τ).sub = (t.subst ρ.sub).subst τ.sub := World.Hom.subst_comp _ _ _

theorem subst_id {k : Kind} (t : Exp S k) : t.subst (Map.id c).sub = t := Exp.subst_var _

end Map

/-- Two copies of each corner, the start and the end of an arrow. -/
def sq (c : Stage S) : Stage S := ⟨c.world, c.corners × Bool, inferInstance⟩

/-- A map of stages on both copies. -/
def Map.sq (ρ : Map c' c) : Map c'.sq c.sq := ⟨ρ.map, Prod.map ρ.fn _root_.id⟩

/-- One of the two copies: the start for `false`, the end for `true`. -/
def side (c : Stage S) (e : Bool) : Map c c.sq := ⟨.id _, fun k => (k, e)⟩

/-- Forget which copy a corner is in. -/
def pr (c : Stage S) : Map c.sq c := ⟨.id _, Prod.fst⟩

theorem sq_id : (Map.id c).sq = .id c.sq := rfl

theorem sq_comp (ρ : Map c' c) (τ : Map c'' c') : (ρ.comp τ).sq = ρ.sq.comp τ.sq := rfl

theorem side_comp (ρ : Map c' c) (e : Bool) : ρ.sq.comp (c'.side e) = (c.side e).comp ρ :=
  Map.ext (World.Hom.comp_id _) rfl

theorem pr_comp (ρ : Map c' c) : c.pr.comp ρ.sq = ρ.comp c'.pr :=
  Map.ext (World.Hom.comp_id _).symm rfl

theorem pr_side (e : Bool) : c.pr.comp (c.side e) = .id c := rfl

/-! ### One more end and path -/

variable {A : Ty S} {a b p : Tm S}

/-- The stage with one more end and one more path from `a` to it. -/
def path (c : Stage S) (h : c.world.Has a A) : Stage S := ⟨c.world.path h, c.corners, c.ne⟩

/-- The map that fills in `b` and `p`. -/
def «at» (c : Stage S) (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) :
    Map c (c.path h) := ⟨.at h hp, _root_.id⟩

/-- The map that fills in `a` and `refl a`. -/
def base (c : Stage S) (h : c.world.Has a A) : Map c (c.path h) := c.at h (.refl h.regular.2 h)

/-- Forget the end and the path. -/
def back (c : Stage S) (h : c.world.Has a A) : Map (c.path h) c := ⟨.back h, _root_.id⟩

/-- A map of stages, with the new end and path sent to the new end and path. -/
def over (h : c.world.Has a A) (ρ : Map c' c) : Map (c'.path (h.sub ρ.map)) (c.path h) :=
  ⟨.over h ρ.map (h.sub ρ.map) rfl rfl, ρ.fn⟩

theorem over_sub (h : c.world.Has a A) (ρ : Map c' c) : (over h ρ).sub = lift (lift ρ.sub) :=
  World.Hom.over_sub h ρ.map _ rfl rfl

theorem over_at (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (ρ : Map c' c) :
    (over h ρ).comp (c'.at (h.sub ρ.map) (hp.sub' ρ.map)) = (c.at h hp).comp ρ :=
  Map.ext (World.Hom.over_at_eq h ρ.map _ rfl rfl hp (hp.sub' ρ.map) rfl rfl) rfl

theorem over_base (h : c.world.Has a A) (ρ : Map c' c) :
    (over h ρ).comp (c'.base (h.sub ρ.map)) = (c.base h).comp ρ :=
  Map.ext (World.Hom.over_base_eq h ρ.map _ rfl rfl) rfl

theorem back_over (h : c.world.Has a A) (ρ : Map c' c) :
    (c.back h).comp (over h ρ) = ρ.comp (c'.back (h.sub ρ.map)) := rfl

theorem back_at (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) :
    (c.back h).comp (c.at h hp) = .id c := rfl

theorem back_base (h : c.world.Has a A) : (c.back h).comp (c.base h) = .id c := rfl

end Stage

open Stage (Map)

variable {c c' c'' : Stage S}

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

/-- The two ends of three corners. -/
def ends (K : Type) (x : K × Bool) : K × Three := (x.1, if x.2 then .far else .mid)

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

/-! ## Maps between two copies of the corners -/

namespace Stage

/-- The copy `i` at the start and the copy `j` at the end. -/
def bits (c : Stage S) (i j : Bool) : Map c.sq c.sq :=
  ⟨.id _, fun x => (x.1, bif x.2 then j else i)⟩

theorem bits_id : c.bits false true = .id c.sq :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

theorem bits_same (i : Bool) : c.bits i i = (c.side i).comp c.pr :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

theorem bits_side (i j e : Bool) : (c.bits i j).comp (c.side e) = c.side (bif e then j else i) := by
  cases e <;> rfl

theorem bits_comp (i j k l : Bool) :
    (c.bits i j).comp (c.bits k l) = c.bits (bif k then j else i) (bif l then j else i) :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

theorem bits_res (i j : Bool) (ρ : Map c' c) : ρ.sq.comp (c'.bits i j) = (c.bits i j).comp ρ.sq :=
  Map.ext (World.Hom.comp_id _) rfl

theorem pr_bits (i j : Bool) : c.pr.comp (c.bits i j) = c.pr := rfl

/-- Three copies of each corner. -/
abbrev tri (c : Stage S) : Stage S := c.on (c.corners × Three)

/-- The first two copies. -/
def fst₃ (c : Stage S) : Map c.sq c.tri := ⟨.id _, Prod.map _root_.id Three.one⟩

/-- The last two copies. -/
def snd₃ (c : Stage S) : Map c.sq c.tri := ⟨.id _, Prod.map _root_.id (Three.two false)⟩

/-- The first and the last copy. -/
def out₃ (c : Stage S) : Map c.sq c.tri := ⟨.id _, Three.ends c.corners⟩

/-- A map of stages on all three copies. -/
def Map.tri (ρ : Map c' c) : Map c'.tri c.tri := ⟨ρ.map, Prod.map ρ.fn _root_.id⟩

theorem tri_fst (ρ : Map c' c) : ρ.tri.comp c'.fst₃ = c.fst₃.comp ρ.sq :=
  Map.ext (World.Hom.comp_id _) rfl

theorem tri_snd (ρ : Map c' c) : ρ.tri.comp c'.snd₃ = c.snd₃.comp ρ.sq :=
  Map.ext (World.Hom.comp_id _) rfl

theorem tri_out (ρ : Map c' c) : ρ.tri.comp c'.out₃ = c.out₃.comp ρ.sq :=
  Map.ext (World.Hom.comp_id _) rfl

theorem fst_snd : c.fst₃.comp (c.side true) = c.snd₃.comp (c.side false) := rfl

theorem out_start : c.out₃.comp (c.side false) = c.fst₃.comp (c.side false) := rfl

theorem out_end : c.out₃.comp (c.side true) = c.snd₃.comp (c.side true) := rfl

/-- The three copies, sent to the copies `i`, `j` and `k` of two. -/
def bits₃ (c : Stage S) (i j k : Bool) : Map c.tri c.sq :=
  ⟨.id _, fun x => (x.1, match x.2 with
    | .mid => i
    | .end => j
    | .far => k)⟩

theorem bits₃_res (i j k : Bool) (ρ : Map c' c) :
    ρ.sq.comp (c'.bits₃ i j k) = (c.bits₃ i j k).comp ρ.tri := Map.ext (World.Hom.comp_id _) rfl

/-- Forget which of the three copies a corner is in. -/
def pr₃ (c : Stage S) : Map c.tri c := ⟨.id _, Prod.fst⟩

theorem pr₃_fst : c.pr₃.comp c.fst₃ = c.pr := rfl

theorem pr₃_snd : c.pr₃.comp c.snd₃ = c.pr := rfl

theorem pr₃_out : c.pr₃.comp c.out₃ = c.pr := rfl

theorem pr₃_res (ρ : Map c' c) : ρ.comp c'.pr₃ = c.pr₃.comp ρ.tri :=
  Map.ext (World.Hom.comp_id _) rfl

theorem pr_bits₃ (i j k : Bool) : c.pr.comp (c.bits₃ i j k) = c.pr₃ := rfl

theorem bits_fst (i j k : Bool) : (c.bits₃ i j k).comp c.fst₃ = c.bits i j :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

theorem bits_snd (i j k : Bool) : (c.bits₃ i j k).comp c.snd₃ = c.bits j k :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

theorem bits_out (i j k : Bool) : (c.bits₃ i j k).comp c.out₃ = c.bits i k :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

end Stage


theorem Stage.side_at {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) (e : Bool) :
    ((c.path h).side e).comp (c.at h hp) = (Stage.at c.sq h hp).comp (c.side e) :=
  Map.ext (World.Hom.comp_id _).symm rfl

theorem Stage.part_at {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) {K : Type} [Nonempty K] (i : K → c.corners) :
    ((c.path h).part i).comp (Stage.at (c.on K) h hp) = (c.at h hp).comp (c.part i) :=
  Map.ext (World.Hom.comp_id _).symm rfl

theorem Stage.pr_at {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) :
    (c.path h).pr.comp (c.at h hp).sq = (c.at h hp).comp c.pr :=
  Map.ext (World.Hom.comp_id _).symm rfl

theorem Stage.sub_side (e : Bool) : (c.side e).sub = (.var : Nat → Tm S) := rfl

theorem Stage.sub_pr : c.pr.sub = (.var : Nat → Tm S) := rfl

theorem Stage.sub_id : (Map.id c).sub = (.var : Nat → Tm S) := rfl

theorem Stage.sub_part {K : Type} [Nonempty K] (i : K → c.corners) :
    (c.part i).sub = (.var : Nat → Tm S) := rfl

namespace Stage

/-- Exchange the two directions of a square. -/
def swap (c : Stage S) : Map c.sq.sq c.sq.sq := ⟨.id _, fun x => ((x.1.1, x.2), x.1.2)⟩

theorem swap_side (e : Bool) : c.swap.comp (c.sq.side e) = c.first e := rfl

theorem swap_first (e : Bool) : c.swap.comp (c.first e) = c.sq.side e := rfl

/-! ### One corner at a time -/

/-- The two copies of the corner `k`. -/
def tooth (c : Stage S) (k : c.corners) : Map (c.on Bool) c.sq := ⟨.id _, fun e => (k, e)⟩

/-- The corner `k`. -/
def dot (c : Stage S) (k : c.corners) : Map (c.on Unit) c := c.part fun _ => k

/-- One of two corners. -/
def tip (c : Stage S) (e : Bool) : Map (c.on Unit) (c.on Bool) := (c.on Bool).dot e

theorem tooth_tip (k : c.corners) (e : Bool) :
    (c.tooth k).comp (c.tip e) = (c.side e).comp (c.dot k) := rfl

/-- The map `ρ` on the corner `k`. -/
def _root_.ComputationalPaths.DependentPath.Stage.Map.dot (ρ : Map c' c) (_ : c'.corners) :
    Map (c'.on Unit) (c.on Unit) := ⟨ρ.map, _root_.id⟩

/-- The map `ρ` on the two copies of the corner `k`. -/
def _root_.ComputationalPaths.DependentPath.Stage.Map.tooth (ρ : Map c' c) (_ : c'.corners) :
    Map (c'.on Bool) (c.on Bool) := ⟨ρ.map, _root_.id⟩

theorem dot_comp (ρ : Map c' c) (k : c'.corners) :
    (c.dot (ρ.fn k)).comp (ρ.dot k) = ρ.comp (c'.dot k) := Map.ext (World.Hom.comp_id _).symm rfl

theorem tooth_comp (ρ : Map c' c) (k : c'.corners) :
    (c.tooth (ρ.fn k)).comp (ρ.tooth k) = ρ.sq.comp (c'.tooth k) :=
  Map.ext (World.Hom.comp_id _).symm rfl

theorem tip_comp (ρ : Map c' c) (k : c'.corners) (e : Bool) :
    (c.tip e).comp (ρ.dot k) = (ρ.tooth k).comp (c'.tip e) :=
  Map.ext (World.Hom.comp_id _).symm rfl

/-- Each corner, in the copy that `ρ` chooses. -/
def mix (ρ : Map c' c.sq) : Map c' c'.sq := ⟨.id _, fun k => (k, (ρ.fn k).2)⟩

theorem mix_comp (ρ : Map c' c.sq) (τ : Map c'' c') :
    τ.sq.comp (mix (ρ.comp τ)) = (mix ρ).comp τ := Map.ext (World.Hom.comp_id _) rfl

theorem pr_mix (ρ : Map c' c.sq) : c'.pr.comp (mix ρ) = .id c' := rfl

theorem sq_mix (ρ : Map c' c.sq) : (c.pr.comp ρ).sq.comp (mix ρ) = ρ :=
  Map.ext (World.Hom.comp_id _) rfl

theorem mix_side (ρ : Map c' c) (e : Bool) : mix ((c.side e).comp ρ) = c'.side e := rfl

end Stage

end ComputationalPaths.DependentPath
