/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Syntax

/-!
# A groupoid model of the typed path calculus

Types denote groupoids: the base type denotes a chosen groupoid `B`, products
denote products, and `A → B` denotes the groupoid of functors and natural
transformations.  Point terms denote functors and path terms denote natural
transformations.  `Interp.sound` says that provably equal path terms have equal
components.

Beta and eta steps denote identities in `Interp.path`.  The more general
`Interp.twisted` lets them denote chosen central arrows, and
`Interp.twisted_sound` says which of the two triangle rules then still hold.
`Independence.lean` uses this.

A groupoid is presented by its objects and its *total* set of arrows, with
source and target maps.  Conversions of points are interpreted by equalities of
functors, and in this presentation no transport of arrows along such equalities
is ever needed.
-/

namespace ComputationalPaths.TypedPath

universe u

theorem congr2 {X Y Z : Sort _} (f : X → Y → Z) {x x' : X} {y y' : Y} (h : x = x') (h' : y = y') :
    f x y = f x' y' := by
  subst h h'; rfl

/-- A groupoid with a single set of arrows. -/
structure Gpd where
  Ob : Type u
  Ar : Type u
  src : Ar → Ob
  tgt : Ar → Ob
  one : Ob → Ar
  inv : Ar → Ar
  mul : (p q : Ar) → tgt p = src q → Ar
  src_one : ∀ x, src (one x) = x
  tgt_one : ∀ x, tgt (one x) = x
  src_inv : ∀ p, src (inv p) = tgt p
  tgt_inv : ∀ p, tgt (inv p) = src p
  src_mul : ∀ p q h, src (mul p q h) = src p
  tgt_mul : ∀ p q h, tgt (mul p q h) = tgt q
  one_mul : ∀ x p h, mul (one x) p h = p
  mul_one : ∀ p x h, mul p (one x) h = p
  mul_inv : ∀ p h, mul p (inv p) h = one (src p)
  inv_mul : ∀ p h, mul (inv p) p h = one (tgt p)
  assoc : ∀ p q r h h' k k', mul (mul p q h) r h' = mul p (mul q r k) k'

attribute [simp] Gpd.src_one Gpd.tgt_one Gpd.src_inv Gpd.tgt_inv Gpd.src_mul Gpd.tgt_mul
  Gpd.one_mul Gpd.mul_one Gpd.mul_inv Gpd.inv_mul

namespace Gpd

theorem mul_congr (C : Gpd.{u}) {p p' q q' : C.Ar} (hp : p = p') (hq : q = q')
    (h : C.tgt p = C.src q) (h' : C.tgt p' = C.src q') : C.mul p q h = C.mul p' q' h' := by
  subst hp hq; rfl

theorem eq_inv_of_mul (C : Gpd.{u}) {p q : C.Ar} (h : C.tgt p = C.src q) {x : C.Ob}
    (e : C.mul p q h = C.one x) : p = C.inv q := by
  have e₁ : C.mul (C.mul p q h) (C.inv q) (by simp) = p := by
    rw [C.assoc _ _ _ _ _ (by simp) (by simp [h])]
    simp
  have e₂ : C.mul (C.mul p q h) (C.inv q) (by simp) = C.inv q := by
    rw [C.mul_congr e rfl _ (by rw [← e]; simp)]
    simp
  exact e₁.symm.trans e₂

/-- Functors. -/
@[ext] structure Fun (C D : Gpd.{u}) where
  ob : C.Ob → D.Ob
  ar : C.Ar → D.Ar
  src_ar : ∀ p, D.src (ar p) = ob (C.src p)
  tgt_ar : ∀ p, D.tgt (ar p) = ob (C.tgt p)
  ar_one : ∀ x, ar (C.one x) = D.one (ob x)
  ar_mul : ∀ p q h, ar (C.mul p q h) = D.mul (ar p) (ar q) (by rw [tgt_ar, src_ar, h])

attribute [simp] Fun.src_ar Fun.tgt_ar Fun.ar_one

/-- Natural transformations. -/
@[ext] structure Nat {C D : Gpd.{u}} (F G : Fun C D) where
  app : C.Ob → D.Ar
  src_app : ∀ x, D.src (app x) = F.ob x
  tgt_app : ∀ x, D.tgt (app x) = G.ob x
  natural : ∀ p, D.mul (F.ar p) (app (C.tgt p)) (by simp [src_app]) =
    D.mul (app (C.src p)) (G.ar p) (by simp [tgt_app])

attribute [simp] Nat.src_app Nat.tgt_app

section Nat
variable {C D : Gpd.{u}} {F G H : Fun C D}

/-- Naturality, with the ends of the arrow given up to equality. -/
theorem Nat.natural' (α : Nat F G) (p : C.Ar) {x y : C.Ob} (hx : C.src p = x) (hy : C.tgt p = y)
    (h h') : D.mul (F.ar p) (α.app y) h = D.mul (α.app x) (G.ar p) h' := by
  subst hx hy; exact α.natural p

/-- The identity transformation between equal functors. -/
def Nat.ofEq (h : F = G) : Nat F G where
  app x := D.one (F.ob x)
  src_app := by simp
  tgt_app := by simp [h]
  natural := by subst h; simp

/-- The inverse of a natural transformation. -/
def Nat.symm (α : Nat F G) : Nat G F where
  app x := D.inv (α.app x)
  src_app := by simp
  tgt_app := by simp
  natural p := by
    have e : D.mul (α.app (C.src p)) (D.mul (G.ar p) (D.inv (α.app (C.tgt p))) (by simp))
        (by simp) = F.ar p := by
      rw [← D.assoc _ _ _ (by simp) (by simp)]
      rw [D.mul_congr (α.natural p).symm rfl _ (by simp)]
      rw [D.assoc _ _ _ _ _ (by simp) (by simp)]
      simp
    rw [D.mul_congr rfl e.symm _ (by simp)]
    rw [← D.assoc _ _ _ (by simp) (by simp)]
    rw [D.mul_congr (D.inv_mul _ (by simp)) rfl _ (by simp)]
    simp

/-- The composite of two natural transformations. -/
def Nat.trans (α : Nat F G) (β : Nat G H) : Nat F H where
  app x := D.mul (α.app x) (β.app x) (by simp)
  src_app := by simp
  tgt_app := by simp
  natural p := by
    rw [← D.assoc _ _ _ (by simp) (by simp)]
    rw [D.mul_congr (α.natural p) rfl _ (by simp)]
    rw [D.assoc _ _ _ _ _ (by simp) (by simp)]
    rw [D.mul_congr rfl (β.natural p) _ (by simp)]
    rw [← D.assoc _ _ _ (by simp) (by simp)]

end Nat

/-- Arrows of the exponential: a natural transformation with its ends. -/
structure Arrow (C D : Gpd.{u}) where
  dom : Fun C D
  cod : Fun C D
  nat : Nat dom cod

theorem Arrow.ext' {C D : Gpd.{u}} {α β : Arrow C D} (h : α.dom = β.dom) (h' : α.cod = β.cod)
    (e : ∀ x, α.nat.app x = β.nat.app x) : α = β := by
  obtain ⟨F, G, a⟩ := α
  obtain ⟨F', G', b⟩ := β
  cases h; cases h'
  congr 1
  exact Nat.ext (funext e)

/-- The groupoid of functors and natural transformations. -/
@[reducible] def exp (C D : Gpd.{u}) : Gpd.{u} where
  Ob := Fun C D
  Ar := Arrow C D
  src α := α.dom
  tgt α := α.cod
  one F := ⟨F, F, .ofEq rfl⟩
  inv α := ⟨_, _, α.nat.symm⟩
  mul α β h := ⟨α.dom, β.cod, (α.nat.trans (.ofEq h)).trans β.nat⟩
  src_one _ := rfl
  tgt_one _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_mul _ _ _ := rfl
  tgt_mul _ _ _ := rfl
  one_mul F α h := by
    refine Arrow.ext' h rfl fun x => ?_
    simp [Nat.trans, Nat.ofEq]
  mul_one α F h := by
    refine Arrow.ext' rfl h.symm fun x => ?_
    simp [Nat.trans, Nat.ofEq]
  mul_inv α h := by
    refine Arrow.ext' rfl rfl fun x => ?_
    simp [Nat.trans, Nat.ofEq, Nat.symm]
  inv_mul α h := by
    refine Arrow.ext' rfl rfl fun x => ?_
    simp [Nat.trans, Nat.ofEq, Nat.symm]
  assoc α β γ h h' k k' := by
    refine Arrow.ext' rfl rfl fun x => ?_
    simp only [Nat.trans, Nat.ofEq, Gpd.mul_one]
    exact D.assoc _ _ _ _ _ _ _

/-- Products. -/
@[reducible] def prod (C D : Gpd.{u}) : Gpd.{u} where
  Ob := C.Ob × D.Ob
  Ar := C.Ar × D.Ar
  src p := (C.src p.1, D.src p.2)
  tgt p := (C.tgt p.1, D.tgt p.2)
  one x := (C.one x.1, D.one x.2)
  inv p := (C.inv p.1, D.inv p.2)
  mul p q h := (C.mul p.1 q.1 (congrArg Prod.fst h), D.mul p.2 q.2 (congrArg Prod.snd h))
  src_one := by simp
  tgt_one := by simp
  src_inv := by simp
  tgt_inv := by simp
  src_mul := by simp
  tgt_mul := by simp
  one_mul := by simp
  mul_one := by simp
  mul_inv := by simp
  inv_mul := by simp
  assoc p q r h h' k k' := Prod.ext (C.assoc _ _ _ _ _ _ _) (D.assoc _ _ _ _ _ _ _)

/-- An arrow `x ⟶ x` for each object `x`, natural in `x`. -/
structure Center (C : Gpd.{u}) where
  app : C.Ob → C.Ar
  src_app : ∀ x, C.src (app x) = x
  tgt_app : ∀ x, C.tgt (app x) = x
  natural : ∀ p, C.mul p (app (C.tgt p)) (by simp [src_app]) =
    C.mul (app (C.src p)) p (by simp [tgt_app])

namespace Center

attribute [simp] Center.src_app Center.tgt_app

/-- The identities. -/
def one (C : Gpd.{u}) : Center C := ⟨C.one, C.src_one, C.tgt_one, by simp⟩

/-- A central arrow at each value of a functor. -/
def nat {C D : Gpd.{u}} (z : Center D) {F F' : Fun C D} (h : F = F') : Nat F F' where
  app x := z.app (F.ob x)
  src_app := by simp
  tgt_app := by simp [h]
  natural p := by
    subst h
    refine (D.mul_congr rfl (by simp) _ (by simp)).trans ((z.natural (F.ar p)).trans ?_)
    exact D.mul_congr (by simp) rfl _ _

/-- Conjugation by central arrows does nothing. -/
theorem conj {C : Gpd.{u}} (z : Center C) (p : C.Ar) {x y : C.Ob} (hx : C.src p = x)
    (hy : C.tgt p = y) :
    C.mul (z.app x) (C.mul p (C.inv (z.app y)) (by simp [hy])) (by simp [hx]) = p := by
  subst hx hy
  rw [← C.assoc _ _ _ (by simp) (by simp)]
  rw [C.mul_congr (z.natural p).symm rfl _ (by simp)]
  rw [C.assoc _ _ _ _ _ (by simp) (by simp)]
  simp

end Center

end Gpd

open Gpd

/-- An interpretation of the graph in a groupoid. -/
structure Interp (G : Graph.{u}) where
  B : Gpd.{u}
  vertex : G.Vertex → B.Ob
  edge : ∀ {v w}, G.Edge v w → B.Ar
  src_edge : ∀ {v w} (e : G.Edge v w), B.src (edge e) = vertex v
  tgt_edge : ∀ {v w} (e : G.Edge v w), B.tgt (edge e) = vertex w

namespace Interp

variable {G : Graph.{u}} (M : Interp G) {Γ Δ : Ctx} {A B : Ty}

/-- The groupoid of a type. -/
@[reducible] def ty : Ty → Gpd.{u}
  | .base => M.B
  | .prod A B => (ty A).prod (ty B)
  | .arr A B => (ty A).exp (ty B)

/-- The groupoid of a context: one component for each variable. -/
@[reducible] def ctx (Γ : Ctx) : Gpd.{u} where
  Ob := ∀ A, Var Γ A → (M.ty A).Ob
  Ar := ∀ A, Var Γ A → (M.ty A).Ar
  src p A x := (M.ty A).src (p A x)
  tgt p A x := (M.ty A).tgt (p A x)
  one γ A x := (M.ty A).one (γ A x)
  inv p A x := (M.ty A).inv (p A x)
  mul p q h A x := (M.ty A).mul (p A x) (q A x) (congrFun (congrFun h A) x)
  src_one := by simp
  tgt_one := by simp
  src_inv := by simp
  tgt_inv := by simp
  src_mul := by simp
  tgt_mul := by simp
  one_mul := by simp
  mul_one := by simp
  mul_inv := by simp
  inv_mul := by simp
  assoc p q r h h' k k' := by funext A x; exact (M.ty A).assoc _ _ _ _ _ _ _

end Interp

/-- Extend an environment by a value for the most recent variable. -/
def push {P : Ty → Type u} {Γ : Ctx} {B : Ty} (γ : ∀ A, Var Γ A → P A) (x : P B) :
    ∀ A, Var (B :: Γ) A → P A
  | _, .zero => x
  | _, .succ y => γ _ y

theorem push_map {P Q : Ty → Type u} (f : ∀ A, P A → Q A) {Γ : Ctx} {B : Ty}
    (γ : ∀ A, Var Γ A → P A) (x : P B) :
    (fun A y => f A (push γ x A y)) = push (fun A y => f A (γ A y)) (f B x) := by
  funext A y; cases y <;> rfl

theorem push_lift {P : Ty → Type u} {Γ Δ : Ctx} {B : Ty} (ρ : Ren Γ Δ)
    (γ : ∀ A, Var Δ A → P A) (x : P B) :
    (fun A y => push γ x A (ρ.lift A y)) = push (fun A y => γ A (ρ A y)) x := by
  funext A y; cases y <;> rfl

namespace Interp

variable {G : Graph.{u}} (M : Interp G) {Γ Δ : Ctx} {A B : Ty}

theorem src_push (γ : (M.ctx Γ).Ar) (p : (M.ty B).Ar) :
    (M.ctx (B :: Γ)).src (push γ p) = push ((M.ctx Γ).src γ) ((M.ty B).src p) :=
  push_map (fun A => (M.ty A).src) γ p

theorem tgt_push (γ : (M.ctx Γ).Ar) (p : (M.ty B).Ar) :
    (M.ctx (B :: Γ)).tgt (push γ p) = push ((M.ctx Γ).tgt γ) ((M.ty B).tgt p) :=
  push_map (fun A => (M.ty A).tgt) γ p

theorem one_push (γ : (M.ctx Γ).Ob) (x : (M.ty B).Ob) :
    (M.ctx (B :: Γ)).one (push γ x) = push ((M.ctx Γ).one γ) ((M.ty B).one x) :=
  push_map (fun A => (M.ty A).one) γ x

theorem mul_push (γ δ : (M.ctx Γ).Ar) (p q : (M.ty B).Ar) (h h' h'') :
    (M.ctx (B :: Γ)).mul (push γ p) (push δ q) h =
      push ((M.ctx Γ).mul γ δ h') ((M.ty B).mul p q h'') := by
  funext A x; cases x <;> rfl

/-- Abstraction of functors. -/
def curry (F : Fun (M.ctx (A :: Γ)) (M.ty B)) : Fun (M.ctx Γ) (M.ty (.arr A B)) where
  ob γ :=
    { ob := fun x => F.ob (push γ x)
      ar := fun p => F.ar (push ((M.ctx Γ).one γ) p)
      src_ar := fun p => by rw [F.src_ar, src_push, Gpd.src_one]
      tgt_ar := fun p => by rw [F.tgt_ar, tgt_push, Gpd.tgt_one]
      ar_one := fun x => by rw [← one_push, F.ar_one]
      ar_mul := fun p q h => by
        rw [← F.ar_mul _ _ (by rw [tgt_push, src_push, h]; simp)]
        rw [M.mul_push _ _ _ _ _ (by simp) h, Gpd.one_mul] }
  ar g :=
    { dom := _
      cod := _
      nat :=
        { app := fun x => F.ar (push g ((M.ty A).one x))
          src_app := fun x => by rw [F.src_ar, src_push, Gpd.src_one]
          tgt_app := fun x => by rw [F.tgt_ar, tgt_push, Gpd.tgt_one]
          natural := fun p => by
            dsimp only
            rw [← F.ar_mul _ _ (by rw [tgt_push, src_push]; simp),
              ← F.ar_mul _ _ (by rw [tgt_push, src_push]; simp),
              M.mul_push _ _ _ _ _ (by simp) (by simp),
              M.mul_push _ _ _ _ _ (by simp) (by simp)]
            simp } }
  src_ar _ := rfl
  tgt_ar _ := rfl
  ar_one γ := by
    refine Arrow.ext' (by simp) (by simp) fun x => ?_
    dsimp only
    rw [← one_push, F.ar_one]
    rfl
  ar_mul g g' h := by
    refine Arrow.ext' (by simp) (by simp) fun x => ?_
    dsimp only [exp, ty, Nat.trans, Nat.ofEq]
    simp only [Gpd.mul_one]
    rw [← F.ar_mul _ _ (by rw [tgt_push, src_push, h]; simp), M.mul_push _ _ _ _ _ h (by simp)]
    simp

/-- Abstraction of natural transformations. -/
def curryNat {F F' : Fun (M.ctx (A :: Γ)) (M.ty B)} (α : Nat F F') :
    Nat (M.curry F) (M.curry F') where
  app γ :=
    { dom := (M.curry F).ob γ
      cod := (M.curry F').ob γ
      nat :=
        { app := fun x => α.app (push γ x)
          src_app := fun x => α.src_app _
          tgt_app := fun x => α.tgt_app _
          natural := fun q => by
            refine α.natural' (push ((M.ctx Γ).one γ) q) ?_ ?_ _ _
            · rw [src_push, Gpd.src_one]
            · rw [tgt_push, Gpd.tgt_one] } }
  src_app _ := rfl
  tgt_app _ := rfl
  natural g := by
    refine Arrow.ext' rfl rfl fun x => ?_
    dsimp only [exp, ty, Nat.trans, Nat.ofEq]
    simp only [Gpd.mul_one]
    refine α.natural' (push g ((M.ty A).one x)) ?_ ?_ _ _
    · rw [src_push, Gpd.src_one]
    · rw [tgt_push, Gpd.tgt_one]

/-- The action of a transformation on an arrow. -/
def appAr {C D : Gpd.{u}} (α : Arrow C D) (p : C.Ar) : D.Ar :=
  D.mul (α.dom.ar p) (α.nat.app (C.tgt p)) (by simp)

@[simp] theorem src_appAr {C D : Gpd.{u}} (α : Arrow C D) (p : C.Ar) :
    D.src (appAr α p) = α.dom.ob (C.src p) := by simp [appAr]

@[simp] theorem tgt_appAr {C D : Gpd.{u}} (α : Arrow C D) (p : C.Ar) :
    D.tgt (appAr α p) = α.cod.ob (C.tgt p) := by simp [appAr]

theorem appAr_one {C D : Gpd.{u}} (F : Fun C D) (p : C.Ar) :
    appAr ((C.exp D).one F) p = F.ar p := by
  simp [appAr, exp, Nat.ofEq]

/-- Interchange. -/
theorem appAr_mul {C D : Gpd.{u}} (α β : Arrow C D) (h : α.cod = β.dom) (p q : C.Ar)
    (h' : C.tgt p = C.src q) (k) :
    appAr ((C.exp D).mul α β h) (C.mul p q h') = D.mul (appAr α p) (appAr β q) k := by
  obtain ⟨F, G, α⟩ := α
  obtain ⟨G', H, β⟩ := β
  cases h
  simp only [appAr, exp, Nat.trans, Nat.ofEq, Gpd.tgt_mul, Fun.ar_mul, Gpd.mul_one]
  rw [D.assoc _ _ _ _ _ (by simp) (by simp [h'])]
  rw [D.assoc _ _ _ _ _ (by simp [h']) (by simp [h'])]
  refine D.mul_congr rfl ?_ _ _
  rw [← D.assoc _ _ _ (by simp) (by simp)]
  rw [D.mul_congr (α.natural q) rfl _ (by simp)]
  rw [D.assoc _ _ _ _ _ (by simp) (by simp)]
  refine D.mul_congr ?_ rfl _ _
  rw [h']

/-- Point terms denote functors. -/
def tm : {Γ : Ctx} → {A : Ty} → Tm G Γ A → Fun (M.ctx Γ) (M.ty A)
  | _, _, .var x =>
    { ob := fun γ => γ _ x, ar := fun g => g _ x, src_ar := fun _ => rfl, tgt_ar := fun _ => rfl
      ar_one := fun _ => rfl, ar_mul := fun _ _ _ => rfl }
  | _, _, .vertex v =>
    { ob := fun _ => M.vertex v, ar := fun _ => M.B.one (M.vertex v)
      src_ar := fun _ => M.B.src_one _, tgt_ar := fun _ => M.B.tgt_one _
      ar_one := fun _ => rfl, ar_mul := fun _ _ _ => (M.B.one_mul _ _ _).symm }
  | _, .prod A B, .pair a b =>
    { ob := fun γ => ((tm a).ob γ, (tm b).ob γ), ar := fun g => ((tm a).ar g, (tm b).ar g)
      src_ar := fun g => Prod.ext ((tm a).src_ar g) ((tm b).src_ar g)
      tgt_ar := fun g => Prod.ext ((tm a).tgt_ar g) ((tm b).tgt_ar g)
      ar_one := fun γ => Prod.ext ((tm a).ar_one γ) ((tm b).ar_one γ)
      ar_mul := fun p q h => Prod.ext ((tm a).ar_mul p q h) ((tm b).ar_mul p q h) }
  | _, _, .fst a =>
    { ob := fun γ => ((tm a).ob γ).1, ar := fun g => ((tm a).ar g).1
      src_ar := fun g => congrArg Prod.fst ((tm a).src_ar g)
      tgt_ar := fun g => congrArg Prod.fst ((tm a).tgt_ar g)
      ar_one := fun γ => congrArg Prod.fst ((tm a).ar_one γ)
      ar_mul := fun p q h => congrArg Prod.fst ((tm a).ar_mul p q h) }
  | _, _, .snd a =>
    { ob := fun γ => ((tm a).ob γ).2, ar := fun g => ((tm a).ar g).2
      src_ar := fun g => congrArg Prod.snd ((tm a).src_ar g)
      tgt_ar := fun g => congrArg Prod.snd ((tm a).tgt_ar g)
      ar_one := fun γ => congrArg Prod.snd ((tm a).ar_one γ)
      ar_mul := fun p q h => congrArg Prod.snd ((tm a).ar_mul p q h) }
  | _, _, .lam b => M.curry (tm b)
  | Γ, _, .app (A := A) (B := B) f a =>
    { ob := fun γ => Fun.ob ((tm f).ob γ) ((tm a).ob γ)
      ar := fun g => appAr (C := M.ty A) (D := M.ty B) ((tm f).ar g) ((tm a).ar g)
      src_ar := fun g => by
        rw [src_appAr, (tm a).src_ar]
        exact congrArg (fun F : Fun (M.ty A) (M.ty B) => F.ob _) ((tm f).src_ar g)
      tgt_ar := fun g => by
        rw [tgt_appAr, (tm a).tgt_ar]
        exact congrArg (fun F : Fun (M.ty A) (M.ty B) => F.ob _) ((tm f).tgt_ar g)
      ar_one := fun γ => by
        rw [(tm f).ar_one, (tm a).ar_one]
        exact (appAr_one (C := M.ty A) (D := M.ty B) _ _).trans (Fun.ar_one _ _)
      ar_mul := fun p q h => by
        rw [(tm f).ar_mul p q h, (tm a).ar_mul p q h]
        exact appAr_mul (C := M.ty A) (D := M.ty B) _ _ _ _ _ _ _ }

/-! ### Renaming and substitution of points -/

theorem fun_ext {C D : Gpd.{u}} {F F' : Fun C D} (h : ∀ x, F.ob x = F'.ob x)
    (h' : ∀ p, F.ar p = F'.ar p) : F = F' :=
  Fun.ext (funext h) (funext h')

theorem tm_ren (t : Tm G Γ A) : ∀ {Δ : Ctx} (ρ : Ren Γ Δ),
    (∀ γ, (M.tm (t.ren ρ)).ob γ = (M.tm t).ob fun A x => γ A (ρ A x)) ∧
    (∀ g, (M.tm (t.ren ρ)).ar g = (M.tm t).ar fun A x => g A (ρ A x)) := by
  induction t with
  | var x => exact fun ρ => ⟨fun _ => rfl, fun _ => rfl⟩
  | vertex v => exact fun ρ => ⟨fun _ => rfl, fun _ => rfl⟩
  | pair a b iha ihb =>
      exact fun ρ => ⟨fun γ => Prod.ext ((iha ρ).1 γ) ((ihb ρ).1 γ),
        fun g => Prod.ext ((iha ρ).2 g) ((ihb ρ).2 g)⟩
  | fst a ih =>
      exact fun ρ => ⟨fun γ => congrArg Prod.fst ((ih ρ).1 γ),
        fun g => congrArg Prod.fst ((ih ρ).2 g)⟩
  | snd a ih =>
      exact fun ρ => ⟨fun γ => congrArg Prod.snd ((ih ρ).1 γ),
        fun g => congrArg Prod.snd ((ih ρ).2 g)⟩
  | lam b ih =>
      intro Δ ρ
      have hob : ∀ γ, (M.tm ((Tm.lam b).ren ρ)).ob γ =
          (M.tm (Tm.lam b)).ob fun A x => γ A (ρ A x) := by
        intro γ
        refine fun_ext (fun x => ?_) (fun p => ?_)
        · exact ((ih ρ.lift).1 _).trans (congrArg _ (push_lift ρ γ x))
        · exact ((ih ρ.lift).2 _).trans (congrArg _ (push_lift ρ ((M.ctx Δ).one γ) p))
      refine ⟨hob, fun g => Arrow.ext' (hob _) (hob _) fun x => ?_⟩
      exact ((ih ρ.lift).2 _).trans (congrArg _ (push_lift ρ g _))
  | app f a ihf iha =>
      intro Δ ρ
      constructor
      · intro γ
        simp only [Tm.ren, tm]
        rw [(ihf ρ).1, (iha ρ).1]
      · intro g
        simp only [Tm.ren, tm]
        rw [(ihf ρ).2, (iha ρ).2]

/-- The value of a substitution. -/
def sub (σ : Sub G Γ Δ) (γ : (M.ctx Δ).Ob) : (M.ctx Γ).Ob := fun A x => (M.tm (σ A x)).ob γ

/-- The action of a substitution on arrows. -/
def subAr (σ : Sub G Γ Δ) (g : (M.ctx Δ).Ar) : (M.ctx Γ).Ar := fun A x => (M.tm (σ A x)).ar g

theorem sub_lift (σ : Sub G Γ Δ) (γ : (M.ctx Δ).Ob) (x : (M.ty B).Ob) :
    M.sub σ.lift (push γ x) = push (M.sub σ γ) x := by
  funext A y
  cases y with
  | zero => rfl
  | succ y => exact (M.tm_ren _ _).1 _

theorem subAr_lift (σ : Sub G Γ Δ) (g : (M.ctx Δ).Ar) (p : (M.ty B).Ar) :
    M.subAr σ.lift (push g p) = push (M.subAr σ g) p := by
  funext A y
  cases y with
  | zero => rfl
  | succ y => exact (M.tm_ren _ _).2 _

theorem subAr_one (σ : Sub G Γ Δ) (γ : (M.ctx Δ).Ob) :
    M.subAr σ ((M.ctx Δ).one γ) = (M.ctx Γ).one (M.sub σ γ) := by
  funext A x; exact (M.tm (σ A x)).ar_one γ

theorem tm_subst (t : Tm G Γ A) : ∀ {Δ : Ctx} (σ : Sub G Γ Δ),
    (∀ γ, (M.tm (t.subst σ)).ob γ = (M.tm t).ob (M.sub σ γ)) ∧
    (∀ g, (M.tm (t.subst σ)).ar g = (M.tm t).ar (M.subAr σ g)) := by
  induction t with
  | var x => exact fun ρ => ⟨fun _ => rfl, fun _ => rfl⟩
  | vertex v => exact fun ρ => ⟨fun _ => rfl, fun _ => rfl⟩
  | pair a b iha ihb =>
      exact fun ρ => ⟨fun γ => Prod.ext ((iha ρ).1 γ) ((ihb ρ).1 γ),
        fun g => Prod.ext ((iha ρ).2 g) ((ihb ρ).2 g)⟩
  | fst a ih =>
      exact fun ρ => ⟨fun γ => congrArg Prod.fst ((ih ρ).1 γ),
        fun g => congrArg Prod.fst ((ih ρ).2 g)⟩
  | snd a ih =>
      exact fun ρ => ⟨fun γ => congrArg Prod.snd ((ih ρ).1 γ),
        fun g => congrArg Prod.snd ((ih ρ).2 g)⟩
  | lam b ih =>
      intro Δ σ
      have hob : ∀ γ, (M.tm ((Tm.lam b).subst σ)).ob γ = (M.tm (Tm.lam b)).ob (M.sub σ γ) := by
        intro γ
        refine fun_ext (fun x => ?_) (fun p => ?_)
        · exact ((ih σ.lift).1 _).trans (congrArg _ (M.sub_lift σ γ x))
        · refine ((ih σ.lift).2 _).trans (congrArg _ ?_)
          rw [subAr_lift, subAr_one]
      refine ⟨hob, fun g => Arrow.ext' ?_ ?_ fun x => ?_⟩
      · refine (hob _).trans (congrArg _ ?_)
        funext A x; exact ((M.tm (σ A x)).src_ar g).symm
      · refine (hob _).trans (congrArg _ ?_)
        funext A x; exact ((M.tm (σ A x)).tgt_ar g).symm
      · exact ((ih σ.lift).2 _).trans (congrArg _ (M.subAr_lift σ g _))
  | app f a ihf iha =>
      intro Δ σ
      constructor
      · intro γ
        simp only [Tm.subst, tm]
        rw [(ihf σ).1, (iha σ).1]
      · intro g
        simp only [Tm.subst, tm]
        rw [(ihf σ).2, (iha σ).2]

theorem sub_inst (u : Tm G Γ B) (γ : (M.ctx Γ).Ob) :
    M.sub (inst u) γ = push γ ((M.tm u).ob γ) := by
  funext A x; cases x <;> rfl

theorem subAr_inst (u : Tm G Γ B) (g : (M.ctx Γ).Ar) :
    M.subAr (inst u) g = push g ((M.tm u).ar g) := by
  funext A x; cases x <;> rfl

/-- Both sides of a beta step denote the same functor. -/
theorem tm_beta (b : Tm G (A :: Γ) B) (a : Tm G Γ A) {c : Tm G Γ B} (h : c = b.subst (inst a)) :
    M.tm (.app (.lam b) a) = M.tm c := by
  subst h
  refine fun_ext (fun γ => ?_) (fun g => ?_)
  · rw [(M.tm_subst b _).1, sub_inst]; rfl
  · rw [(M.tm_subst b _).2, subAr_inst]
    refine ((M.tm b).ar_mul _ _ ?_).symm.trans (congrArg _ ?_)
    · rw [tgt_push, src_push]; simp
    · refine (M.mul_push _ _ _ _ _ (by simp) (by simp)).trans ?_
      simp

/-- Both sides of an eta step denote the same functor. -/
theorem tm_eta (f : Tm G Γ (.arr A B)) {c : Tm G Γ (.arr A B)}
    (h : c = .lam (.app (f.ren wk) (.var .zero))) : M.tm f = M.tm c := by
  subst h
  have hob : ∀ γ, (M.tm f).ob γ =
      (M.tm (.lam (.app (f.ren wk) (.var .zero)))).ob γ := by
    intro γ
    refine fun_ext (C := M.ty A) (D := M.ty B) (fun x => ?_) (fun p => ?_)
    · exact (congrArg (fun F : Fun (M.ty A) (M.ty B) => F.ob x)
        ((M.tm_ren f wk).1 (push γ x))).symm
    · refine Eq.symm ((congrArg (fun F : Arrow (M.ty A) (M.ty B) => appAr F p)
        ((M.tm_ren f wk).2 (push ((M.ctx Γ).one γ) p))).trans ?_)
      refine (congrArg (fun F : Arrow (M.ty A) (M.ty B) => appAr F p)
        ((M.tm f).ar_one γ)).trans ?_
      exact appAr_one (C := M.ty A) (D := M.ty B) _ _
  refine fun_ext hob (fun g => Arrow.ext' (C := M.ty A) (D := M.ty B) ?_ ?_ fun x => ?_)
  · exact ((M.tm f).src_ar g).trans (hob _)
  · exact ((M.tm f).tgt_ar g).trans (hob _)
  · refine Eq.symm ((congrArg
      (fun F : Arrow (M.ty A) (M.ty B) => appAr F ((M.ty A).one x))
      ((M.tm_ren f wk).2 (push g ((M.ty A).one x)))).trans ?_)
    change appAr (C := M.ty A) (D := M.ty B) ((M.tm f).ar g) ((M.ty A).one x) = _
    simp [appAr]

/-! ### Path terms

Beta and eta relate points that denote the same functor, so they could all
denote identities, and in `path` they do.  The rules other than the two
triangles hold more generally: a beta or eta step may denote any central arrow
at its end point, chosen once for each type.  `Independence.lean` uses such a
choice to show that the triangles do not follow from the other rules. -/

/-- A choice of central arrows for the five kinds of step. -/
structure Twist where
  fst : ∀ A, Center (M.ty A)
  snd : ∀ A, Center (M.ty A)
  pair : ∀ A, Center (M.ty A)
  beta : ∀ A, Center (M.ty A)
  eta : ∀ A, Center (M.ty A)

/-- All steps denote identities. -/
def Twist.one : M.Twist := ⟨fun _ => .one _, fun _ => .one _, fun _ => .one _, fun _ => .one _,
  fun _ => .one _⟩

/-- What a triangle says about the central arrows. -/
def Twist.Holds {M : Interp G} (w : M.Twist) : Triangle → Prop
  | .pair => ∀ (A B : Ty) (x : (M.ty (.prod A B)).Ob),
      (M.ty (.prod A B)).mul ((w.pair (.prod A B)).app x) ((w.fst A).app x.1, (w.snd B).app x.2)
        (((w.pair (.prod A B)).tgt_app x).trans
          (Prod.ext ((w.fst A).src_app x.1).symm ((w.snd B).src_app x.2).symm)) =
        (M.ty (.prod A B)).one x
  | .lam => ∀ (A B : Ty) (F : (M.ty (.arr A B)).Ob),
      (M.ty (.arr A B)).mul ((w.eta (.arr A B)).app F) ⟨F, F, (w.beta B).nat rfl⟩
        ((w.eta (.arr A B)).tgt_app F) = (M.ty (.arr A B)).one F

/-- Path terms denote natural transformations.  A beta or eta step denotes the
chosen central arrows. -/
def twisted (w : M.Twist) : {Γ : Ctx} → {A : Ty} → {a b : Tm G Γ A} → PathTm a b →
    Nat (M.tm a) (M.tm b)
  | _, _, _, _, .edge e =>
    { app := fun _ => M.edge e, src_app := fun _ => M.src_edge e, tgt_app := fun _ => M.tgt_edge e
      natural := fun _ => (M.B.one_mul _ _ _).trans (M.B.mul_one _ _ _).symm }
  | _, _, _, _, .refl _ => .ofEq rfl
  | _, _, _, _, .fstBeta (A := A) _ _ => (w.fst A).nat rfl
  | _, _, _, _, .sndBeta (B := B) _ _ => (w.snd B).nat rfl
  | _, _, _, _, .pairEta _ => (w.pair _).nat rfl
  | _, _, _, _, .beta b a h => (w.beta _).nat (M.tm_beta b a h)
  | _, _, _, _, .eta f h => (w.eta _).nat (M.tm_eta f h)
  | _, _, _, _, .symm p => (twisted w p).symm
  | _, _, _, _, .trans p q => (twisted w p).trans (twisted w q)
  | _, _, _, _, .pair p q =>
    { app := fun γ => ((twisted w p).app γ, (twisted w q).app γ)
      src_app := fun γ => Prod.ext ((twisted w p).src_app γ) ((twisted w q).src_app γ)
      tgt_app := fun γ => Prod.ext ((twisted w p).tgt_app γ) ((twisted w q).tgt_app γ)
      natural := fun g => Prod.ext ((twisted w p).natural g) ((twisted w q).natural g) }
  | _, _, _, _, .fst p =>
    { app := fun γ => ((twisted w p).app γ).1
      src_app := fun γ => congrArg Prod.fst ((twisted w p).src_app γ)
      tgt_app := fun γ => congrArg Prod.fst ((twisted w p).tgt_app γ)
      natural := fun g => congrArg Prod.fst ((twisted w p).natural g) }
  | _, _, _, _, .snd p =>
    { app := fun γ => ((twisted w p).app γ).2
      src_app := fun γ => congrArg Prod.snd ((twisted w p).src_app γ)
      tgt_app := fun γ => congrArg Prod.snd ((twisted w p).tgt_app γ)
      natural := fun g => congrArg Prod.snd ((twisted w p).natural g) }
  | _, _, _, _, .lam p => M.curryNat (twisted w p)
  | Γ, _, _, _, .app (A := A) (B := B) (f := f) (f' := f') (a := a) (a' := a') p q =>
    { app := fun γ => appAr (C := M.ty A) (D := M.ty B) ((twisted w p).app γ) ((twisted w q).app γ)
      src_app := fun γ => by
        rw [src_appAr, (twisted w q).src_app]
        exact congrArg (fun F : Fun (M.ty A) (M.ty B) => F.ob _) ((twisted w p).src_app γ)
      tgt_app := fun γ => by
        rw [tgt_appAr, (twisted w q).tgt_app]
        exact congrArg (fun F : Fun (M.ty A) (M.ty B) => F.ob _) ((twisted w p).tgt_app γ)
      natural := fun g => by
        refine (appAr_mul (C := M.ty A) (D := M.ty B) _ _ (by
            exact ((M.tm f).tgt_ar g).trans ((twisted w p).src_app _).symm) _ _ (by
              simp) _).symm.trans ?_
        refine Eq.trans ?_ (appAr_mul (C := M.ty A) (D := M.ty B) _ _ (by
            exact ((twisted w p).tgt_app _).trans ((M.tm f').src_ar g).symm) _ _ (by simp) _)
        exact congr2 (appAr (C := M.ty A) (D := M.ty B))
          ((twisted w p).natural g) ((twisted w q).natural g) }

theorem twisted_ren (w : M.Twist) {a b : Tm G Γ A} (p : PathTm a b) : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (γ),
    (M.twisted w (p.ren ρ)).app γ = (M.twisted w p).app fun A x => γ A (ρ A x) := by
  induction p with
  | edge e => exact fun _ _ => rfl
  | refl a => exact fun ρ γ => congrArg (Gpd.one _) ((M.tm_ren a ρ).1 γ)
  | fstBeta a b => exact fun ρ γ => congrArg (w.fst _).app ((M.tm_ren (Tm.pair a b).fst ρ).1 γ)
  | sndBeta a b => exact fun ρ γ => congrArg (w.snd _).app ((M.tm_ren (Tm.pair a b).snd ρ).1 γ)
  | pairEta a => exact fun ρ γ => congrArg (w.pair _).app ((M.tm_ren a ρ).1 γ)
  | beta b a h => exact fun ρ γ => congrArg (w.beta _).app ((M.tm_ren (.app (.lam b) a) ρ).1 γ)
  | eta f h => exact fun ρ γ => congrArg (w.eta _).app ((M.tm_ren f ρ).1 γ)
  | symm p ih => exact fun ρ γ => congrArg _ (ih ρ γ)
  | trans p q ih ih' => exact fun ρ γ => Gpd.mul_congr _ (ih ρ γ) (ih' ρ γ) _ _
  | pair p q ih ih' => exact fun ρ γ => Prod.ext (ih ρ γ) (ih' ρ γ)
  | fst p ih => exact fun ρ γ => congrArg Prod.fst (ih ρ γ)
  | snd p ih => exact fun ρ γ => congrArg Prod.snd (ih ρ γ)
  | @lam Γ A B b b' p ih =>
      intro Δ ρ γ
      refine Arrow.ext' ((M.tm_ren (.lam b) ρ).1 γ) ((M.tm_ren (.lam b') ρ).1 γ) fun x => ?_
      exact (ih ρ.lift _).trans (congrArg _ (push_lift ρ γ x))
  | app p q ih ih' => exact fun ρ γ => congr2 appAr (ih ρ γ) (ih' ρ γ)

theorem twisted_subst (w : M.Twist) {a b : Tm G Γ A} (p : PathTm a b) :
    ∀ {Δ : Ctx} (σ : Sub G Γ Δ) (γ),
    (M.twisted w (p.subst σ)).app γ = (M.twisted w p).app (M.sub σ γ) := by
  induction p with
  | edge e => exact fun _ _ => rfl
  | refl a => exact fun σ γ => congrArg (Gpd.one _) ((M.tm_subst a σ).1 γ)
  | fstBeta a b => exact fun σ γ => congrArg (w.fst _).app ((M.tm_subst (Tm.pair a b).fst σ).1 γ)
  | sndBeta a b => exact fun σ γ => congrArg (w.snd _).app ((M.tm_subst (Tm.pair a b).snd σ).1 γ)
  | pairEta a => exact fun σ γ => congrArg (w.pair _).app ((M.tm_subst a σ).1 γ)
  | beta b a h => exact fun σ γ => congrArg (w.beta _).app ((M.tm_subst (.app (.lam b) a) σ).1 γ)
  | eta f h => exact fun σ γ => congrArg (w.eta _).app ((M.tm_subst f σ).1 γ)
  | symm p ih => exact fun σ γ => congrArg _ (ih σ γ)
  | trans p q ih ih' => exact fun σ γ => Gpd.mul_congr _ (ih σ γ) (ih' σ γ) _ _
  | pair p q ih ih' => exact fun σ γ => Prod.ext (ih σ γ) (ih' σ γ)
  | fst p ih => exact fun σ γ => congrArg Prod.fst (ih σ γ)
  | snd p ih => exact fun σ γ => congrArg Prod.snd (ih σ γ)
  | @lam Γ A B b b' p ih =>
      intro Δ σ γ
      refine Arrow.ext' ((M.tm_subst (.lam b) σ).1 γ) ((M.tm_subst (.lam b') σ).1 γ) fun x => ?_
      exact (ih σ.lift _).trans (congrArg _ (M.sub_lift σ γ x))
  | app p q ih ih' => exact fun σ γ => congr2 appAr (ih σ γ) (ih' σ γ)

/-- The value of a path of substitutions. -/
def twistedSub (w : M.Twist) {σ τ : Sub G Γ Δ} (q : SubPath σ τ) (γ : (M.ctx Δ).Ob) :
    (M.ctx Γ).Ar :=
  fun A x => (M.twisted w (q A x)).app γ

theorem twistedSub_lift (w : M.Twist) {σ τ : Sub G Γ Δ} (q : SubPath σ τ) (γ : (M.ctx Δ).Ob)
    (x : (M.ty B).Ob) :
    M.twistedSub w q.lift (push γ x) = push (M.twistedSub w q γ) ((M.ty B).one x) := by
  funext A y
  cases y with
  | zero => rfl
  | succ y => exact M.twisted_ren _ _ _ _

theorem twisted_act (w : M.Twist) (t : Tm G Γ A) :
    ∀ {Δ : Ctx} {σ τ : Sub G Γ Δ} (q : SubPath σ τ) (γ),
    (M.twisted w (t.act q)).app γ = (M.tm t).ar (M.twistedSub w q γ) := by
  induction t with
  | var x => exact fun _ _ => rfl
  | vertex v => exact fun _ _ => rfl
  | pair a b ih ih' => exact fun q γ => Prod.ext (ih q γ) (ih' q γ)
  | fst a ih => exact fun q γ => congrArg Prod.fst (ih q γ)
  | snd a ih => exact fun q γ => congrArg Prod.snd (ih q γ)
  | lam b ih =>
      intro Δ σ τ q γ
      refine Arrow.ext' ?_ ?_ fun x => ?_
      · refine ((M.tm_subst (.lam b) σ).1 γ).trans (congrArg (M.tm (.lam b)).ob ?_)
        funext A x; exact ((M.twisted w (q A x)).src_app γ).symm
      · refine ((M.tm_subst (.lam b) τ).1 γ).trans (congrArg (M.tm (.lam b)).ob ?_)
        funext A x; exact ((M.twisted w (q A x)).tgt_app γ).symm
      · exact (ih q.lift _).trans (congrArg _ (M.twistedSub_lift w q γ x))
  | app f a ih ih' => exact fun q γ => congr2 appAr (ih q γ) (ih' q γ)

theorem twistedSub_inst (w : M.Twist) {u u' : Tm G Γ B} (q : PathTm u u') (γ : (M.ctx Γ).Ob) :
    M.twistedSub w (instPath q) γ = push ((M.ctx Γ).one γ) ((M.twisted w q).app γ) := by
  funext A x; cases x <;> rfl

/-- Path terms with every computation step interpreted by an identity. -/
abbrev path {a b : Tm G Γ A} (p : PathTm a b) : Nat (M.tm a) (M.tm b) := M.twisted (.one M) p

theorem path_ren {a b : Tm G Γ A} (p : PathTm a b) : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (γ),
    (M.path (p.ren ρ)).app γ = (M.path p).app fun A x => γ A (ρ A x) :=
  M.twisted_ren _ p

theorem path_subst {a b : Tm G Γ A} (p : PathTm a b) : ∀ {Δ : Ctx} (σ : Sub G Γ Δ) (γ),
    (M.path (p.subst σ)).app γ = (M.path p).app (M.sub σ γ) :=
  M.twisted_subst _ p

/-- The value of a path of substitutions, with every computation step interpreted
by an identity. -/
abbrev subPath {σ τ : Sub G Γ Δ} (q : SubPath σ τ) (γ : (M.ctx Δ).Ob) : (M.ctx Γ).Ar :=
  M.twistedSub (.one M) q γ

theorem subPath_lift {σ τ : Sub G Γ Δ} (q : SubPath σ τ) (γ : (M.ctx Δ).Ob) (x : (M.ty B).Ob) :
    M.subPath q.lift (push γ x) = push (M.subPath q γ) ((M.ty B).one x) :=
  M.twistedSub_lift _ q γ x

theorem path_act (t : Tm G Γ A) : ∀ {Δ : Ctx} {σ τ : Sub G Γ Δ} (q : SubPath σ τ) (γ),
    (M.path (t.act q)).app γ = (M.tm t).ar (M.subPath q γ) :=
  M.twisted_act _ t

theorem subPath_inst {u u' : Tm G Γ B} (q : PathTm u u') (γ : (M.ctx Γ).Ob) :
    M.subPath (instPath q) γ = push ((M.ctx Γ).one γ) ((M.path q).app γ) :=
  M.twistedSub_inst _ q γ

/-- Points joined by a computation denote the same functor. -/
theorem tm_comp {a b : Tm G Γ A} (p : PathTm a b) : p.IsComp → M.tm a = M.tm b := by
  induction p with
  | edge e => exact False.elim
  | refl a => exact fun _ => rfl
  | fstBeta a b => exact fun _ => rfl
  | sndBeta a b => exact fun _ => rfl
  | pairEta a => exact fun _ => rfl
  | beta b a h => exact fun _ => M.tm_beta b a h
  | eta f h => exact fun _ => M.tm_eta f h
  | symm p ih => exact fun h => (ih h).symm
  | trans p q ih ih' => exact fun h => (ih h.1).trans (ih' h.2)
  | pair p q ih ih' => intro h; simp only [tm, ih h.1, ih' h.2]
  | fst p ih => intro h; simp only [tm, ih h]
  | snd p ih => intro h; simp only [tm, ih h]
  | lam p ih => intro h; simp only [tm, ih h]
  | app p q ih ih' => intro h; simp only [tm, ih h.1, ih' h.2]

/-- Convertible points denote the same functor. -/
theorem tm_conv {a b : Tm G Γ A} : Conv a b → M.tm a = M.tm b
  | ⟨h⟩ => M.tm_comp h.1 h.2

/-- Computations are interpreted by identities. -/
theorem path_comp {a b : Tm G Γ A} (p : PathTm a b) :
    p.IsComp → ∀ γ, (M.path p).app γ = (M.ty A).one ((M.tm a).ob γ) := by
  induction p with
  | edge e => exact False.elim
  | refl a => exact fun _ _ => rfl
  | fstBeta a b => exact fun _ _ => rfl
  | sndBeta a b => exact fun _ _ => rfl
  | pairEta a => exact fun _ _ => rfl
  | beta b a h => exact fun _ _ => rfl
  | eta f h => exact fun _ _ => rfl
  | @symm Γ A a b p ih =>
      intro h γ
      refine (congrArg _ (ih h γ)).trans ?_
      rw [← M.tm_comp p h]
      exact (Gpd.eq_inv_of_mul _ (by simp) (Gpd.one_mul _ _ _ (by simp))).symm
  | @trans Γ A a b c p q ih ih' =>
      intro h γ
      refine (Gpd.mul_congr _ (ih h.1 γ) (ih' h.2 γ) _ ?_).trans (Gpd.mul_one _ _ _ _)
      rw [M.tm_comp p h.1]; simp
  | pair p q ih ih' => exact fun h γ => Prod.ext (ih h.1 γ) (ih' h.2 γ)
  | fst p ih => exact fun h γ => congrArg Prod.fst (ih h γ)
  | snd p ih => exact fun h γ => congrArg Prod.snd (ih h γ)
  | lam p ih =>
      exact fun h γ => Arrow.ext' rfl
        (congrArg (fun F => (M.curry F).ob γ) (M.tm_comp p h).symm) fun x => ih h _
  | @app Γ A B f f' a a' p q ih ih' =>
      exact fun h γ => (congr2 appAr (ih h.1 γ) (ih' h.2 γ)).trans <|
        (appAr_one (C := M.ty A) (D := M.ty B) _ _).trans (Fun.ar_one _ _)

theorem path_conj {a a' b b' : Tm G Γ A} (h : Comp a a') (p : PathTm a' b') (h' : Comp b' b) (γ) :
    (M.path (.conj h.1 p h'.1)).app γ = (M.path p).app γ := by
  have e := M.path_comp h.1 h.2 γ
  have e' := M.path_comp h'.1 h'.2 γ
  refine (Gpd.mul_congr _ e ((Gpd.mul_congr _ rfl e' _ (by simp)).trans
    (Gpd.mul_one _ _ _ _)) _ ?_).trans (Gpd.one_mul _ _ _ _)
  rw [M.tm_comp h.1 h.2]; simp

/-- **Soundness**, for the calculus with the triangles in `S`: equal path terms
have equal components as soon as the central arrows satisfy those triangles. -/
theorem twisted_sound (w : M.Twist) {S : Triangle → Prop} (hS : ∀ t, S t → w.Holds t)
    {a b : Tm G Γ A} {p q : PathTm a b} (h : PathEqWith S p q) :
    ∀ γ, (M.twisted w p).app γ = (M.twisted w q).app γ := by
  induction h with
  | rfl p => exact fun _ => rfl
  | sym _ ih => exact fun γ => (ih γ).symm
  | tr _ _ ih ih' => exact fun γ => (ih γ).trans (ih' γ)
  | symm_congr _ ih => exact fun γ => congrArg _ (ih γ)
  | trans_congr _ _ ih ih' => exact fun γ => Gpd.mul_congr _ (ih γ) (ih' γ) _ _
  | pair_congr _ _ ih ih' => exact fun γ => Prod.ext (ih γ) (ih' γ)
  | fst_congr _ ih => exact fun γ => congrArg Prod.fst (ih γ)
  | snd_congr _ ih => exact fun γ => congrArg Prod.snd (ih γ)
  | lam_congr _ ih => exact fun γ => Arrow.ext' rfl rfl fun x => ih _
  | app_congr _ _ ih ih' => exact fun γ => congr2 appAr (ih γ) (ih' γ)
  | assoc p q r => exact fun γ => Gpd.assoc _ _ _ _ _ _ _ _
  | refl_trans p => exact fun γ => Gpd.one_mul _ _ _ _
  | trans_refl p => exact fun γ => Gpd.mul_one _ _ _ _
  | trans_symm p =>
      exact fun γ => (Gpd.mul_inv _ _ _).trans (congrArg _ ((M.twisted w p).src_app γ))
  | symm_trans p =>
      exact fun γ => (Gpd.inv_mul _ _ _).trans (congrArg _ ((M.twisted w p).tgt_app γ))
  | pair_trans p p' q q' => exact fun γ => rfl
  | fst_trans p p' => exact fun γ => rfl
  | snd_trans p p' => exact fun γ => rfl
  | lam_trans p p' =>
      refine fun γ => Arrow.ext' rfl rfl fun x => ?_
      simp only [twisted, Nat.trans, exp, ty, Nat.ofEq, Gpd.mul_one]
      rfl
  | @app_trans Γ A B f f' f'' a a' a'' p p' q q' =>
      exact fun γ => appAr_mul (C := M.ty A) (D := M.ty B) _ _ _ _ _ _ _
  | pair_triangle h a b => exact fun γ => hS _ h _ _ _
  | @lam_triangle h Γ A B b =>
      intro γ
      have hd : (M.tm (.lam (.app ((Tm.lam b).ren wk) (.var .zero)))).ob γ =
          (M.tm (.lam b)).ob γ := congrArg (fun F => F.ob γ) (M.tm_eta (.lam b) rfl).symm
      refine Eq.trans ?_ (hS _ h A B ((M.tm (.lam b)).ob γ))
      refine Gpd.mul_congr (M.ty (.arr A B)) rfl ?_ _ _
      exact Arrow.ext' (C := M.ty A) (D := M.ty B) hd rfl fun x =>
        congrArg (fun F : Fun (M.ty A) (M.ty B) => (w.beta B).app (F.ob x)) hd
  | fst_beta p q =>
      exact fun γ => ((w.fst _).conj _ ((M.twisted w p).src_app γ)
        ((M.twisted w p).tgt_app γ)).symm
  | snd_beta p q =>
      exact fun γ => ((w.snd _).conj _ ((M.twisted w q).src_app γ)
        ((M.twisted w q).tgt_app γ)).symm
  | pair_eta p =>
      exact fun γ => ((w.pair _).conj _ ((M.twisted w p).src_app γ)
        ((M.twisted w p).tgt_app γ)).symm
  | @beta Γ A B b b' p a =>
      intro γ
      have hx := ((M.twisted w (p.subst (inst a))).src_app γ).trans
        (congrArg (fun F => F.ob γ) (M.tm_beta b a rfl)).symm
      have hy := ((M.twisted w (p.subst (inst a))).tgt_app γ).trans
        (congrArg (fun F => F.ob γ) (M.tm_beta b' a rfl)).symm
      refine Eq.trans ?_ ((w.beta B).conj _ hx hy).symm
      rw [twisted_subst, sub_inst]
      have e : (M.tm b).ar (push ((M.ctx Γ).one γ) ((M.ty A).one ((M.tm a).ob γ))) =
          (M.ty B).one ((M.tm b).ob (push γ ((M.tm a).ob γ))) :=
        (congrArg _ (M.one_push γ _).symm).trans ((M.tm b).ar_one _)
      exact (Gpd.mul_congr _ e (congrArg (M.twisted w p).app
        (congrArg (push γ) ((M.ty A).tgt_one _))) _ (by simp)).trans (Gpd.one_mul _ _ _ _)
  | @beta_act Γ A B b a a' q =>
      intro γ
      have hx := ((M.twisted w (b.act (instPath q))).src_app γ).trans
        (congrArg (fun F => F.ob γ) (M.tm_beta b a rfl)).symm
      have hy := ((M.twisted w (b.act (instPath q))).tgt_app γ).trans
        (congrArg (fun F => F.ob γ) (M.tm_beta b a' rfl)).symm
      refine Eq.trans ?_ ((w.beta B).conj _ hx hy).symm
      rw [twisted_act, twistedSub_inst]
      exact appAr_one (C := M.ty A) (D := M.ty B) _ _
  | @eta Γ A B f f' p =>
      intro γ
      let m := PathTm.lam ((p.ren wk).app (.refl (.var .zero)))
      have hx := ((M.twisted w m).src_app γ).trans
        (congrArg (fun F => F.ob γ) (M.tm_eta f rfl)).symm
      have hy := ((M.twisted w m).tgt_app γ).trans
        (congrArg (fun F => F.ob γ) (M.tm_eta f' rfl)).symm
      refine Eq.trans ?_ ((w.eta _).conj _ hx hy).symm
      refine Arrow.ext' (C := M.ty A) (D := M.ty B) ?_ ?_ fun x => ?_
      · exact ((M.twisted w p).src_app γ).trans (congrArg (fun F => F.ob γ) (M.tm_eta f rfl))
      · exact ((M.twisted w p).tgt_app γ).trans (congrArg (fun F => F.ob γ) (M.tm_eta f' rfl))
      · refine Eq.symm ((congrArg
          (fun F : Arrow (M.ty A) (M.ty B) => appAr F ((M.ty A).one x))
          (M.twisted_ren w p wk (push γ x))).trans ?_)
        change appAr (C := M.ty A) (D := M.ty B) ((M.twisted w p).app γ) ((M.ty A).one x) = _
        simp [appAr]

theorem one_holds : ∀ t, (Twist.one M).Holds t
  | .pair => fun _ _ _ => Gpd.one_mul _ _ _ _
  | .lam => fun _ _ _ => Gpd.one_mul _ _ _ _

/-- **Soundness.** Equal path terms have equal components. -/
theorem sound {a b : Tm G Γ A} {p q : PathTm a b} (h : PathEq p q) :
    ∀ γ, (M.path p).app γ = (M.path q).app γ :=
  M.twisted_sound (.one M) (fun t _ => M.one_holds t) (pathEqWith_all.2 h)

/-- Soundness as a library `Path` between the two separately computed components.
It fails for path terms that some groupoid tells apart. -/
noncomputable def soundPath {a b : Tm G Γ A} {p q : PathTm a b} (h : PathEq p q)
    (γ : (M.ctx Γ).Ob) : Path ((M.path p).app γ) ((M.path q).app γ) :=
  Path.stepChain (M.sound h γ)

end Interp

end ComputationalPaths.TypedPath
