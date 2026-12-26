/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SetGroupoid
import ComputationalPaths.Path.TypeTheory.DependentPath.Syntax

/-!
# Values of the groupoid model

In the groupoid model of `Model.lean` every type denotes a groupoid that varies
along the context.  The points of all these groupoids lie in one type `Pt M`, and
their arrows in one type `Ar M`.  So the value of a raw term is defined whether or
not the term has a type.

* `Model S`: a groupoid that interprets the graph, and a set with an action of
  that groupoid for each family symbol.
* `Skel`: the shape of a type, which forgets the points in it.  `Skel.interp` gives
  the points and the arrows of each shape.
* `Pt M`, `Ar M`: a shape with a point, or with an arrow, of that shape.
* `Arrow M`: an arrow together with its ends.
* `Pt.set`, `Pt.mem`, `Ar.bij`: sets, elements of sets and bijections, for the universe.
* `Pt.fn`, `Pt.app`, `Pt.fn_ext`: functions, with their action on arrows.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u w

variable {G : Graph.{u}}

/-- Data for the groupoid model: a groupoid for the base type, and for each family
symbol a set over each point with an action of the arrows. -/
structure Model (S : Families.{u} G) extends Interp G where
  /-- Points of all families. -/
  El : Type u
  /-- The points of a family over a base point. -/
  Fib : S.Sym → B.Ob → El → Prop
  /-- Transport along an arrow. -/
  act : B.Ar → El → El
  act_fib : ∀ {F p x}, Fib F (B.src p) x → Fib F (B.tgt p) (act p x)
  act_one : ∀ {F v x}, Fib F v x → act (B.one v) x = x
  act_mul : ∀ {F p q x} (h : B.tgt p = B.src q), Fib F (B.src p) x →
    act (B.mul p q h) x = act q (act p x)
  /-- The given points. -/
  pt : ∀ {F v}, S.Pt F v → El
  pt_fib : ∀ {F v} (x : S.Pt F v), Fib F (vertex v) (pt x)
  act_pt : ∀ {F v w} {e : G.Edge v w} {x : S.Pt F v} {y : S.Pt F w},
    S.Over e x y → act (edge e) (pt x) = pt y
  /-- A loop at each point of the base that commutes with all arrows.  The eta step
  for pairs of base points is read as this loop on the first component.  The
  identity loops always qualify. -/
  turn : B.Ob → B.Ar
  src_turn : ∀ v, B.src (turn v) = v
  tgt_turn : ∀ v, B.tgt (turn v) = v
  turn_natural : ∀ p, B.mul (turn (B.src p)) p (tgt_turn _) =
    B.mul p (turn (B.tgt p)) (src_turn _).symm
  /-- If the calculus has the triangle rule for pairs, there is no turn. -/
  turn_eq : S.Triangle → ∀ v, turn v = B.one v
  /-- Another such loop.  Function extensionality adds it to every path in the base.
  Without the value rule nothing in the calculus says how the paths of `fnExt` compute, so
  any choice gives a model. -/
  bend : B.Ob → B.Ar
  src_bend : ∀ v, B.src (bend v) = v
  tgt_bend : ∀ v, B.tgt (bend v) = v
  bend_natural : ∀ p, B.mul (bend (B.src p)) p (tgt_bend _) =
    B.mul p (bend (B.tgt p)) (src_bend _).symm
  /-- With one of the two value rules for extensionality there is no such loop. -/
  bend_eq : S.ExtBeta ∨ S.ExtRefl → ∀ v, bend v = B.one v
  /-- A permutation of each set that commutes with all bijections.  The eta step for pairs of
  points of the universe is read as this permutation of the first component. -/
  setTurn : ∀ X : Type u, X ≃ X := fun X => Equiv.refl X
  setTurn_natural : ∀ {X Y : Type u} (e : X ≃ Y) (x : X), setTurn Y (e x) = e (setTurn X x) := by
    intros; rfl
  /-- If the calculus has the triangle rule for pairs, nothing is permuted. -/
  setTurn_eq : S.Triangle → ∀ X, setTurn X = Equiv.refl X := by intros; rfl
  /-- Another such permutation, for the paths of `fnExt` between points of the universe. -/
  setBend : ∀ X : Type u, X ≃ X := fun X => Equiv.refl X
  setBend_natural : ∀ {X Y : Type u} (e : X ≃ Y) (x : X), setBend Y (e x) = e (setBend X x) := by
    intros; rfl
  /-- With one of the two value rules for extensionality nothing is permuted. -/
  setBend_eq : S.ExtBeta ∨ S.ExtRefl → ∀ X, setBend X = Equiv.refl X := by intros; rfl

attribute [simp] Model.src_turn Model.tgt_turn Model.src_bend Model.tgt_bend

variable {S : Families.{u} G}

namespace Model

/-- The arrow of a base path, with its ends. -/
def arrowAux (M : Model S) : {v w : G.Vertex} → BasePath G v w →
    { p : M.B.Ar // M.B.src p = M.vertex v ∧ M.B.tgt p = M.vertex w }
  | _, _, .edge e => ⟨M.edge e, M.src_edge e, M.tgt_edge e⟩
  | _, _, .refl v => ⟨M.B.one (M.vertex v), M.B.src_one _, M.B.tgt_one _⟩
  | _, _, .symm p =>
      let a := M.arrowAux p
      ⟨M.B.inv a.1, (M.B.src_inv _).trans a.2.2, (M.B.tgt_inv _).trans a.2.1⟩
  | _, _, .trans p q =>
      let a := M.arrowAux p
      let b := M.arrowAux q
      ⟨M.B.mul a.1 b.1 (a.2.2.trans b.2.1.symm), (M.B.src_mul _ _ _).trans a.2.1,
        (M.B.tgt_mul _ _ _).trans b.2.2⟩

/-- The arrow of a base path. -/
def arrow (M : Model S) {v w : G.Vertex} (p : BasePath G v w) : M.B.Ar := (M.arrowAux p).1

theorem src_arrow (M : Model S) {v w : G.Vertex} (p : BasePath G v w) :
    M.B.src (M.arrow p) = M.vertex v := (M.arrowAux p).2.1

theorem tgt_arrow (M : Model S) {v w : G.Vertex} (p : BasePath G v w) :
    M.B.tgt (M.arrow p) = M.vertex w := (M.arrowAux p).2.2

/-- The model validates the relations: related base paths have the same arrow. -/
def Validates (M : Model S) (R : Relations G) : Prop :=
  ∀ v w (p q : BasePath G v w), R v w p q → M.arrow p = M.arrow q

end Model

/-! ## Points and arrows -/

/-- The shape of the values of a type.  It forgets which points a type depends on. -/
inductive Skel where
  /-- Points of the base. -/
  | base
  /-- Points of a family. -/
  | el
  /-- Pairs. -/
  | pair (k l : Skel)
  /-- Functions. -/
  | fn (k l : Skel)
  /-- Arrows, as points of an identity type. -/
  | id (k : Skel)
  /-- Sets, as points of the universe. -/
  | set
  /-- Elements of sets. -/
  | mem
  /-- Natural numbers. -/
  | nat

namespace Skel

/-- The points and the arrows of a shape.  A function has an action on arrows, and an
arrow between two functions gives an arrow for each arrow of the domain. -/
@[reducible] def interp (M : Model S) : Skel → Type (u + 1) × Type (u + 1)
  | base => (ULift.{u + 1} (Option M.B.Ob), ULift.{u + 1} (Option M.B.Ar))
  | el => (ULift.{u + 1} (Option M.El), PUnit)
  | pair k l => ((k.interp M).1 × (l.interp M).1, (k.interp M).2 × (l.interp M).2)
  | fn k l =>
      (((k.interp M).1 → (l.interp M).1) ×
          ((k.interp M).1 → (k.interp M).1 → (k.interp M).2 → (l.interp M).2),
        (k.interp M).1 → (k.interp M).1 → (k.interp M).2 → (l.interp M).2)
  | id k => ((k.interp M).2, PUnit)
  | set => (Type u, Option SetAr.{u})
  | mem => (Option SetPt.{u}, PUnit)
  | nat => (ULift.{u + 1} Nat, PUnit)

/-- A point and an arrow of each shape, for terms that make no sense. -/
def dflt (M : Model S) : (k : Skel) → (k.interp M).1 × (k.interp M).2
  | base => (⟨none⟩, ⟨none⟩)
  | el => (⟨none⟩, ⟨⟩)
  | pair k l => (((k.dflt M).1, (l.dflt M).1), ((k.dflt M).2, (l.dflt M).2))
  | fn _ l => ((fun _ => (l.dflt M).1, fun _ _ _ => (l.dflt M).2), fun _ _ _ => (l.dflt M).2)
  | id k => ((k.dflt M).2, ⟨⟩)
  | set => (PUnit, none)
  | mem => (none, ⟨⟩)
  | nat => (⟨0⟩, ⟨⟩)

/-- The identity arrow at a point. -/
def one (M : Model S) : (k : Skel) → (k.interp M).1 → (k.interp M).2
  | base, x => ⟨x.down.map M.B.one⟩
  | el, _ => ⟨⟩
  | pair k l, x => (k.one M x.1, l.one M x.2)
  | fn _ _, f => f.2
  | id _, _ => ⟨⟩
  | set, X => some (setGpd.one X)
  | mem, _ => ⟨⟩
  | nat, _ => ⟨⟩

/-- The shapes with only one arrow value.  They are the shapes of types without loops. -/
def Plain : Skel → Prop
  | base => False
  | el => True
  | pair k l => k.Plain ∧ l.Plain
  | fn _ l => l.Plain
  | id _ => True
  | set => False
  | mem => True
  | nat => True

theorem Plain.eq {M : Model S} : ∀ {k : Skel}, k.Plain → ∀ r s : (k.interp M).2, r = s
  | el, _, _, _ => rfl
  | pair _ _, h, _, _ => Prod.ext (h.1.eq _ _) (h.2.eq _ _)
  | fn _ l, h, r, s => funext fun x => funext fun y => funext fun p =>
      Plain.eq (k := l) h (r x y p) (s x y p)
  | id _, _, _, _ => rfl
  | mem, _, _, _ => rfl
  | nat, _, _, _ => rfl

end Skel

/-- A point of some shape. -/
structure Pt (M : Model S) where
  /-- The shape. -/
  sk : Skel
  /-- The point. -/
  val : (sk.interp M).1

/-- An arrow of some shape, without its ends. -/
structure Ar (M : Model S) where
  /-- The shape. -/
  sk : Skel
  /-- The arrow. -/
  val : (sk.interp M).2

/-- An arrow with its ends. -/
@[ext] structure Arrow (M : Model S) where
  /-- Where it starts. -/
  src : Pt M
  /-- Where it ends. -/
  tgt : Pt M
  /-- The arrow. -/
  ar : Ar M

variable {M : Model S}

namespace Pt

/-- A point of the base. -/
def ob (x : M.B.Ob) : Pt M := ⟨.base, ⟨some x⟩⟩

/-- A point of a family. -/
def el (x : M.El) : Pt M := ⟨.el, ⟨some x⟩⟩

/-- A set. -/
def set (X : Type u) : Pt M := ⟨.set, X⟩

/-- An element of a set. -/
def mem (x : SetPt.{u}) : Pt M := ⟨.mem, some x⟩

/-- A natural number. -/
def num (n : Nat) : Pt M := ⟨.nat, ⟨n⟩⟩

/-- The number that a point is, and zero for points of other shapes. -/
def toNat : Pt M → Nat
  | ⟨.nat, n⟩ => n.down
  | _ => 0

/-- A pair. -/
def pair (x y : Pt M) : Pt M := ⟨.pair x.sk y.sk, (x.val, y.val)⟩

/-- The first component. -/
def fst : Pt M → Pt M
  | ⟨.pair k _, x⟩ => ⟨k, x.1⟩
  | x => x

/-- The second component. -/
def snd : Pt M → Pt M
  | ⟨.pair _ l, x⟩ => ⟨l, x.2⟩
  | x => x

/-- The identity arrow. -/
def one (x : Pt M) : Ar M := ⟨x.sk, x.sk.one M x.val⟩

/-- A point that stands for nothing. -/
def dflt (M : Model S) (k : Skel) : Pt M := ⟨k, (k.dflt M).1⟩

open Classical in
/-- Read a point at a given shape. -/
noncomputable def as (k : Skel) (x : Pt M) : (k.interp M).1 :=
  if h : x.sk = k then h ▸ x.val else (k.dflt M).1

/-- The arrow that a point of an identity type is. -/
def toAr : Pt M → Ar M
  | ⟨.id k, r⟩ => ⟨k, r⟩
  | x => x.one

end Pt

namespace Ar

/-- An arrow of the base. -/
def ar (p : M.B.Ar) : Ar M := ⟨.base, ⟨some p⟩⟩

/-- A bijection. -/
def bij (p : SetAr.{u}) : Ar M := ⟨.set, some p⟩

/-- A pair of arrows. -/
def pair (x y : Ar M) : Ar M := ⟨.pair x.sk y.sk, (x.val, y.val)⟩

/-- The first component. -/
def fst : Ar M → Ar M
  | ⟨.pair k _, x⟩ => ⟨k, x.1⟩
  | x => x

/-- The second component. -/
def snd : Ar M → Ar M
  | ⟨.pair _ l, x⟩ => ⟨l, x.2⟩
  | x => x

/-- An arrow that stands for nothing. -/
def dflt (M : Model S) (k : Skel) : Ar M := ⟨k, (k.dflt M).2⟩

instance : Nonempty (Ar M) := ⟨dflt M .base⟩

open Classical in
/-- Read an arrow at a given shape. -/
noncomputable def as (k : Skel) (x : Ar M) : (k.interp M).2 :=
  if h : x.sk = k then h ▸ x.val else (k.dflt M).2

/-- An arrow as a point of an identity type. -/
def toPt (r : Ar M) : Pt M := ⟨.id r.sk, r.val⟩

open Classical in
/-- The composite of two arrows of the base, or of two bijections. -/
noncomputable def mul : Ar M → Ar M → Ar M
  | ⟨.base, ⟨some p⟩⟩, ⟨.base, ⟨some q⟩⟩ =>
      if h : M.B.tgt p = M.B.src q then ar (M.B.mul p q h) else dflt M .base
  | ⟨.set, some p⟩, ⟨.set, some q⟩ =>
      if h : p.tgt = q.src then bij (setGpd.mul p q h) else dflt M .set
  | r, _ => r

/-- The action of an arrow of the base on a point of a family, and of a bijection on an
element. -/
noncomputable def act : Ar M → Pt M → Pt M
  | ⟨.base, ⟨some p⟩⟩, ⟨.el, ⟨some x⟩⟩ => .el (M.act p x)
  | ⟨.set, some p⟩, ⟨.mem, some x⟩ => .mem (x.act p)
  | _, x => x

end Ar

namespace Arrow

instance : Nonempty (Arrow M) := ⟨⟨.dflt M .base, .dflt M .base, .dflt M .base⟩⟩

/-- The identity arrow, with its ends. -/
def one (x : Pt M) : Arrow M := ⟨x, x, x.one⟩

/-- A pair of arrows. -/
def pair (r s : Arrow M) : Arrow M := ⟨r.src.pair s.src, r.tgt.pair s.tgt, r.ar.pair s.ar⟩

/-- The first component. -/
def fst (r : Arrow M) : Arrow M := ⟨r.src.fst, r.tgt.fst, r.ar.fst⟩

/-- The second component. -/
def snd (r : Arrow M) : Arrow M := ⟨r.src.snd, r.tgt.snd, r.ar.snd⟩

/-- The arrow and its ends have the shape `k`. -/
structure Of (k : Skel) (r : Arrow M) : Prop where
  src : r.src.sk = k
  tgt : r.tgt.sk = k
  ar : r.ar.sk = k

end Arrow

/-! ## Functions -/

/-- The function that `f` gives on points and `φ` on arrows. -/
noncomputable def Pt.fn (k l : Skel) (f : Pt M → Pt M) (φ : Arrow M → Ar M) : Pt M :=
  ⟨.fn k l, (fun x => (f ⟨k, x⟩).as l, fun x y r => (φ ⟨⟨k, x⟩, ⟨k, y⟩, ⟨k, r⟩⟩).as l)⟩

/-- The arrow between functions that `φ` gives. -/
noncomputable def Ar.fn (k l : Skel) (φ : Arrow M → Ar M) : Ar M :=
  ⟨.fn k l, fun x y r => (φ ⟨⟨k, x⟩, ⟨k, y⟩, ⟨k, r⟩⟩).as l⟩

/-- Apply a function to a point. -/
noncomputable def Pt.app : Pt M → Pt M → Pt M
  | ⟨.fn k l, f⟩, x => ⟨l, f.1 (x.as k)⟩
  | x, _ => x

/-- Apply an arrow between functions to an arrow. -/
noncomputable def Ar.app : Ar M → Arrow M → Ar M
  | ⟨.fn k l, φ⟩, r => ⟨l, φ (r.src.as k) (r.tgt.as k) (r.ar.as k)⟩
  | x, _ => x

/-- Apply an arrow between functions to an arrow, with the ends. -/
noncomputable def Arrow.app (α r : Arrow M) : Arrow M :=
  ⟨α.src.app r.src, α.tgt.app r.tgt, α.ar.app r⟩

/-! ## Laws of values -/

namespace Pt

theorem as_mk {k : Skel} {x : Pt M} (h : x.sk = k) : (⟨k, x.as k⟩ : Pt M) = x := by
  subst h; simp [as]

theorem ob_inj {x y : M.B.Ob} (h : ob x = ob y) : x = y := by
  simpa [ob] using h

theorem el_inj {x y : M.El} (h : el x = el y) : x = y := by
  simpa [el] using h

theorem set_inj {X Y : Type u} (h : (set X : Pt M) = set Y) : X = Y := by
  simpa [set] using h

theorem mem_inj {x y : SetPt.{u}} (h : (mem x : Pt M) = mem y) : x = y := by
  simpa [mem] using h

@[simp] theorem fst_pair (x y : Pt M) : (pair x y).fst = x := rfl

@[simp] theorem snd_pair (x y : Pt M) : (pair x y).snd = y := rfl

theorem pair_eta {k l : Skel} {x : Pt M} (h : x.sk = .pair k l) : pair x.fst x.snd = x := by
  obtain ⟨_, x⟩ := x; cases h; rfl

@[simp] theorem toAr_toPt (r : Ar M) : r.toPt.toAr = r := rfl

theorem toPt_toAr {k : Skel} {x : Pt M} (h : x.sk = .id k) : x.toAr.toPt = x := by
  obtain ⟨_, x⟩ := x; cases h; rfl

theorem toAr_sk {k : Skel} {x : Pt M} (h : x.sk = .id k) : x.toAr.sk = k := by
  obtain ⟨_, x⟩ := x; cases h; rfl

theorem app_fn {k l : Skel} {f : Pt M → Pt M} {φ : Arrow M → Ar M} {x : Pt M} (h : x.sk = k)
    (h' : (f x).sk = l) : (fn k l f φ).app x = f x := by
  change (⟨l, (f ⟨k, x.as k⟩).as l⟩ : Pt M) = _
  rw [as_mk h, as_mk h']

theorem app_sk {k l : Skel} {f : Pt M} (h : f.sk = .fn k l) (x : Pt M) : (f.app x).sk = l := by
  obtain ⟨_, f⟩ := f; cases h; rfl

/-- Points of a type without loops have the same identity arrow. -/
theorem one_eq {k : Skel} (hk : k.Plain) {x y : Pt M} (hx : x.sk = k) (hy : y.sk = k) :
    x.one = y.one := by
  obtain ⟨_, x⟩ := x
  obtain ⟨_, y⟩ := y
  cases hx; cases hy
  exact congrArg (Ar.mk _) (hk.eq _ _)

end Pt

namespace Ar

theorem as_mk {k : Skel} {x : Ar M} (h : x.sk = k) : (⟨k, x.as k⟩ : Ar M) = x := by
  subst h; simp [as]

theorem ar_inj {p q : M.B.Ar} (h : ar p = ar q) : p = q := by
  simpa [ar] using h

theorem toPt_inj {r s : Ar M} (h : r.toPt = s.toPt) : r = s := congrArg Pt.toAr h

theorem pair_eta {k l : Skel} {x : Ar M} (h : x.sk = .pair k l) : pair x.fst x.snd = x := by
  obtain ⟨_, x⟩ := x; cases h; rfl

theorem bij_inj {p q : SetAr.{u}} (h : (bij p : Ar M) = bij q) : p = q := by
  simpa [bij] using h

/-- A plain shape has one arrow value. -/
theorem eq_of_plain {k : Skel} (hk : k.Plain) {r s : Ar M} (hr : r.sk = k) (hs : s.sk = k) :
    r = s := by
  obtain ⟨_, r⟩ := r
  obtain ⟨_, s⟩ := s
  cases hr; cases hs
  exact congrArg (Ar.mk _) (hk.eq _ _)

theorem mul_bij {p q : SetAr.{u}} (h : p.tgt = q.src) :
    mul (bij p) (bij q) = (bij (setGpd.mul p q h) : Ar M) := by
  simp only [mul, bij, dif_pos h]

theorem mul_ar {p q : M.B.Ar} (h : M.B.tgt p = M.B.src q) :
    mul (ar p) (ar q) = (ar (M.B.mul p q h) : Ar M) := by
  simp only [mul, ar, dif_pos h]

theorem app_fn {k l : Skel} {φ : Arrow M → Ar M} {r : Arrow M} (h : r.Of k) (h' : (φ r).sk = l) :
    (fn k l φ).app r = φ r := by
  change (⟨l, (φ ⟨⟨k, r.src.as k⟩, ⟨k, r.tgt.as k⟩, ⟨k, r.ar.as k⟩⟩).as l⟩ : Ar M) = _
  rw [Pt.as_mk h.src, Pt.as_mk h.tgt, as_mk h.ar, as_mk h']

theorem app_sk {k l : Skel} {φ : Ar M} (h : φ.sk = .fn k l) (r : Arrow M) :
    (φ.app r).sk = l := by
  obtain ⟨_, φ⟩ := φ; cases h; rfl

/-- Arrows between functions are equal if they agree on all arrows. -/
theorem fn_ext {k l : Skel} {φ ψ : Ar M} (h : φ.sk = .fn k l) (h' : ψ.sk = .fn k l)
    (e : ∀ r : Arrow M, r.Of k → φ.app r = ψ.app r) : φ = ψ := by
  obtain ⟨_, φ⟩ := φ
  obtain ⟨_, ψ⟩ := ψ
  cases h; cases h'
  refine congrArg (Ar.mk (.fn k l)) ?_
  funext x y r
  have := e ⟨⟨k, x⟩, ⟨k, y⟩, ⟨k, r⟩⟩ ⟨rfl, rfl, rfl⟩
  simpa [app, as, Pt.as] using this

end Ar

/-- Functions are equal if they agree on all points and arrows. -/
theorem Pt.fn_ext {k l : Skel} {f f' : Pt M} (h : f.sk = .fn k l) (h' : f'.sk = .fn k l)
    (e : ∀ x : Pt M, x.sk = k → f.app x = f'.app x)
    (e' : ∀ r : Arrow M, r.Of k → f.one.app r = f'.one.app r) : f = f' := by
  have e₂ : f.one = f'.one := by
    exact Ar.fn_ext (l := l) h h' e'
  obtain ⟨_, f⟩ := f
  obtain ⟨_, f'⟩ := f'
  cases h; cases h'
  refine congrArg (Pt.mk (.fn k l)) (Prod.ext ?_ ?_)
  · funext x
    have := e ⟨k, x⟩ rfl
    simpa [app, as] using this
  · simpa [one, Skel.one] using e₂

namespace Arrow

theorem one_of {k : Skel} {x : Pt M} (h : x.sk = k) : (one x).Of k := ⟨h, h, h⟩

theorem pair_eta {k l : Skel} {r : Arrow M} (h : r.Of (.pair k l)) : pair r.fst r.snd = r :=
  Arrow.ext (Pt.pair_eta h.src) (Pt.pair_eta h.tgt) (Ar.pair_eta h.ar)

theorem pair_ext {k l : Skel} {r s : Arrow M} (h : r.Of (.pair k l)) (h' : s.Of (.pair k l))
    (e : r.fst = s.fst) (e' : r.snd = s.snd) : r = s := by
  rw [← pair_eta h, ← pair_eta h', e, e']

end Arrow

/-- A permutation, as an arrow of the groupoid of sets. -/
def SetAr.loop {X : Type u} (e : X ≃ X) : SetAr.{u} := ⟨X, X, e⟩

theorem SetAr.loop_natural {l : ∀ X : Type u, X ≃ X}
    (h : ∀ {X Y : Type u} (e : X ≃ Y) (x : X), l Y (e x) = e (l X x)) (p : SetAr.{u}) :
    setGpd.mul (loop (l p.src)) p rfl = setGpd.mul p (loop (l p.tgt)) rfl := by
  obtain ⟨X, Y, e⟩ := p
  exact congrArg (SetAr.mk X Y) (Equiv.ext fun x => (h e x).symm)

/-- Add the loop `bend` to an arrow of the base, and the permutation `setBend` to a bijection.
Other arrows stay as they are. -/
def Ar.bend : Ar M → Ar M
  | ⟨.base, ⟨some p⟩⟩ => .ar (M.B.mul p (M.bend (M.B.tgt p)) (M.src_bend _).symm)
  | ⟨.set, some p⟩ => .bij (setGpd.mul p (.loop (M.setBend p.tgt)) rfl)
  | r => r

theorem Ar.bend_ar (p : M.B.Ar) : (Ar.ar p : Ar M).bend =
    .ar (M.B.mul p (M.bend (M.B.tgt p)) (M.src_bend _).symm) := rfl

theorem Ar.bend_bij (p : SetAr.{u}) : (Ar.bij p : Ar M).bend =
    .bij (setGpd.mul p (.loop (M.setBend p.tgt)) rfl) := rfl

theorem Ar.bend_of_ne {r : Ar M} (h : r.sk ≠ .base) (h' : r.sk ≠ .set) : r.bend = r := by
  unfold bend
  split
  · exact absurd rfl h
  · exact absurd rfl h'
  · rfl

/-- If the values of extensionality paths compute, nothing bends. -/
theorem Ar.bend_eq_self (h : S.ExtBeta ∨ S.ExtRefl) (r : Ar M) : r.bend = r := by
  unfold bend
  split
  · exact congrArg Ar.ar ((Gpd.mul_congr _ _root_.rfl (M.bend_eq h _) _ (by simp)).trans
      (M.B.mul_one _ _ _))
  · rw [M.setBend_eq h]; exact congrArg Ar.bij (setGpd.mul_one _ _ rfl)
  · rfl

/-- `Ar.bend` for an arrow with its ends. -/
def Arrow.bend (r : Arrow M) : Arrow M := ⟨r.src, r.tgt, r.ar.bend⟩

/-- Natural loops on two sides keep a square of a groupoid commutative. -/
theorem _root_.ComputationalPaths.TypedPath.Gpd.loop_square {N : Gpd.{w}} {l : N.Ob → N.Ar}
    (sl : ∀ v, N.src (l v) = v) (tl : ∀ v, N.tgt (l v) = v)
    (nat : ∀ p, N.mul (l (N.src p)) p (tl _) = N.mul p (l (N.tgt p)) (sl _).symm)
    {p q a b : N.Ar} (h : N.tgt p = N.src b)
    (h' : N.tgt a = N.src q) (e : N.mul p b h = N.mul a q h')
    (k : N.tgt p = N.src (N.mul b (l (N.tgt b)) (sl _).symm))
    (k' : N.tgt (N.mul a (l (N.tgt a)) (sl _).symm) = N.src q) :
    N.mul p (N.mul b (l (N.tgt b)) (sl _).symm) k =
      N.mul (N.mul a (l (N.tgt a)) (sl _).symm) q k' := by
  have et : N.tgt b = N.tgt q := by simpa using congrArg N.tgt e
  have hq : N.tgt a = N.src (N.mul (l (N.src q)) q (tl _)) := by simp [h', sl]
  have hq' : N.tgt a = N.src (N.mul q (l (N.tgt q)) (sl _).symm) := by simp [h']
  calc _ = N.mul (N.mul p b h) (l (N.tgt b)) (by simp [sl]) := (N.assoc _ _ _ _ _ _ _).symm
    _ = N.mul (N.mul a q h') (l (N.tgt q)) (by simp [sl]) :=
        Gpd.mul_congr _ e (congrArg _ et) _ _
    _ = N.mul a (N.mul q (l (N.tgt q)) (sl _).symm) hq' := N.assoc _ _ _ _ _ _ _
    _ = N.mul a (N.mul (l (N.src q)) q (tl _)) hq := Gpd.mul_congr _ _root_.rfl (nat q).symm _ _
    _ = N.mul (N.mul a (l (N.src q)) (by simp [h', sl])) q (by simp [tl]) :=
        (N.assoc _ _ _ _ _ _ _).symm
    _ = _ := Gpd.mul_congr _ (Gpd.mul_congr _ _root_.rfl (congrArg _ h'.symm) _ _) _root_.rfl _ _

/-- Bent sides keep a square of the base commutative. -/
theorem Model.bend_square {p q a b : M.B.Ar} (h : M.B.tgt p = M.B.src b)
    (h' : M.B.tgt a = M.B.src q) (e : M.B.mul p b h = M.B.mul a q h')
    (k : M.B.tgt p = M.B.src (M.B.mul b (M.bend (M.B.tgt b)) (M.src_bend _).symm))
    (k' : M.B.tgt (M.B.mul a (M.bend (M.B.tgt a)) (M.src_bend _).symm) = M.B.src q) :
    M.B.mul p (M.B.mul b (M.bend (M.B.tgt b)) (M.src_bend _).symm) k =
      M.B.mul (M.B.mul a (M.bend (M.B.tgt a)) (M.src_bend _).symm) q k' :=
  Gpd.loop_square M.src_bend M.tgt_bend M.bend_natural h h' e k k'

/-- The arrow of the eta step at a pair.  At a pair of base points it turns the
first component, at a pair of sets it permutes the first one, and elsewhere it is the
identity. -/
def Pt.turn : Pt M → Ar M
  | ⟨.pair .base .base, (⟨some x⟩, ⟨some y⟩)⟩ => (Ar.ar (M.turn x)).pair (.ar (M.B.one y))
  | ⟨.pair .set .set, (X, Y)⟩ => (Ar.bij (.loop (M.setTurn X))).pair (.bij (setGpd.one Y))
  | x => x.one

theorem Pt.turn_eq_one (h : S.Triangle) (x : Pt M) : x.turn = x.one := by
  unfold turn
  split
  · rw [M.turn_eq h]; rfl
  · rw [M.setTurn_eq h]; rfl
  · rfl

theorem Pt.turn_of_ne {k l : Skel} (h : ¬ (k = .base ∧ l = .base)) (h' : ¬ (k = .set ∧ l = .set))
    {x : Pt M} (hx : x.sk = .pair k l) : x.turn = x.one := by
  unfold turn
  split
  · cases hx; exact absurd ⟨rfl, rfl⟩ h
  · cases hx; exact absurd ⟨rfl, rfl⟩ h'
  · rfl

end ComputationalPaths.DependentPath
