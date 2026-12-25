/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.GlobularFoundations
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Chains of labelled edges

Chains in a graph, with the maps between them, concatenation, flattening of chains of chains, and
lifts of chains along a map.
-/

namespace ComputationalPaths.Path.OmegaFoundations

universe u v w u₁

/-- A composable, endpoint-indexed finite chain. -/
inductive Chain {O : Type u} (E : O → O → Type v) : O → O → Type (max u v) where
  | nil (x : O) : Chain E x x
  | cons {x y z : O} : E x y → Chain E y z → Chain E x z

namespace Chain

variable {O : Type u} {E : O → O → Type v} {F : O → O → Type w}

/-- Concatenate two chains. -/
def append {x y z : O} (p : Chain E x y) (q : Chain E y z) : Chain E x z :=
  match p with
  | .nil _ => q
  | .cons e p => .cons e (append p q)

/-- Apply a map to every edge of a chain. -/
def map (f : {x y : O} → E x y → F x y) {x y : O} : Chain E x y → Chain F x y
  | .nil x => .nil x
  | .cons e p => .cons (f e) (map f p)

theorem map_map {D : O → O → Type u₁}
    (f : {x y : O} → E x y → F x y) (g : {x y : O} → F x y → D x y)
    {x y : O} (p : Chain E x y) : (p.map f).map g = p.map (fun e => g (f e)) := by
  induction p with
  | nil => rfl
  | cons e p ih => exact _root_.congrArg (Chain.cons (g (f e))) ih

theorem map_congr (f g : {x y : O} → E x y → F x y)
    (h : ∀ {x y} (e : E x y), f e = g e) {x y : O} (p : Chain E x y) :
    p.map f = p.map g := by
  induction p with
  | nil => rfl
  | cons e p ih => exact _root_.congrArg₂ Chain.cons (h e) ih

theorem map_heq {D : O → O → Type w} (hFD : F = D)
    (f : {x y : O} → E x y → F x y) (g : {x y : O} → E x y → D x y)
    (h : ∀ {x y} (e : E x y), HEq (f e) (g e)) {x y : O} (p : Chain E x y) :
    HEq (p.map f) (p.map g) := by
  cases hFD
  exact heq_of_eq (map_congr f g (fun e => eq_of_heq (h e)) p)

theorem map_id {x y : O} (p : Chain E x y) : p.map (fun e => e) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => exact _root_.congrArg (Chain.cons e) ih

theorem append_assoc {x y z t : O} (p : Chain E x y) (q : Chain E y z) (r : Chain E z t) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e p ih => exact _root_.congrArg (Chain.cons e) (ih q)

theorem map_append (f : {x y : O} → E x y → F x y) {x y z : O}
    (p : Chain E x y) (q : Chain E y z) :
    (p.append q).map f = (p.map f).append (q.map f) := by
  induction p with
  | nil => rfl
  | cons e p ih => exact _root_.congrArg (Chain.cons (f e)) (ih q)

end Chain

namespace Chain

/-- Pair labels only when their images in a common boundary chain agree.
The equality of chains supplies both matching intermediate vertices and
the individual boundary equalities required by the label operation. -/
noncomputable def zipOver {O : Type u} {E F D R : O → O → Type v}
    (s : {x y : O} → E x y → D x y)
    (t : {x y : O} → F x y → D x y)
    (op : {x y : O} → (e : E x y) → (f : F x y) → s e = t f → R x y)
    {x y : O} (p : Chain E x y) (q : Chain F x y)
    (h : p.map s = q.map t) : Chain R x y := by
  induction p with
  | nil x =>
    cases q with
    | nil => exact .nil x
    | cons f q => cases h
  | @cons x z y e p ih =>
    cases q with
    | nil => cases h
    | @cons _ z' _ f q =>
      simp only [map] at h
      have hi : z = z' ∧ HEq (s e) (t f) ∧ HEq (p.map s) (q.map t) := by
        injection h with hx hz hy he hp
        exact ⟨hz, he, hp⟩
      have hz := hi.1
      have he := hi.2.1
      have hp := hi.2.2
      cases hz
      have he' := eq_of_heq he
      have hp' := eq_of_heq hp
      exact .cons (op e f he') (ih q hp')

theorem map_zipOver_left {O : Type u} {E F D R B : O → O → Type v}
    (s : {x y : O} → E x y → D x y)
    (t : {x y : O} → F x y → D x y)
    (op : {x y : O} → (e : E x y) → (f : F x y) → s e = t f → R x y)
    (b : {x y : O} → R x y → B x y) (l : {x y : O} → E x y → B x y)
    (law : ∀ {x y} (e : E x y) (f : F x y) (h : s e = t f), b (op e f h) = l e)
    {x y : O} (p : Chain E x y) (q : Chain F x y) (h : p.map s = q.map t) :
    (zipOver s t op p q h).map b = p.map l := by
  induction p with
  | nil x =>
    cases q with
    | nil => rfl
    | cons f q => cases h
  | @cons x z y e p ih =>
    cases q with
    | nil => cases h
    | @cons _ z' _ f q =>
      have hc := h
      simp only [map] at hc
      injection hc with hx hz hy he hp
      cases hz
      have he' := eq_of_heq he
      have hp' := eq_of_heq hp
      change Chain.cons (b (op e f he')) ((zipOver s t op p q hp').map b) =
        Chain.cons (l e) (p.map l)
      exact _root_.congrArg₂ Chain.cons (law e f he') (ih q hp')

theorem zipOver_map_left {O : Type u} {E D : O → O → Type v}
    (s t : {x y : O} → E x y → D x y)
    (op : {x y : O} → (e f : E x y) → s e = t f → E x y)
    (i : {x y : O} → E x y → E x y)
    (hi : ∀ {x y} (e : E x y), s (i e) = t e)
    (law : ∀ {x y} (e : E x y), op (i e) e (hi e) = e)
    {x y : O} (p : Chain E x y) :
    zipOver s t op (p.map i) p
      ((map_map i s p).trans (map_congr _ t hi p)) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => exact _root_.congrArg₂ Chain.cons (law e) ih

theorem zipOver_map_right {O : Type u} {E D : O → O → Type v}
    (s t : {x y : O} → E x y → D x y)
    (op : {x y : O} → (e f : E x y) → s e = t f → E x y)
    (i : {x y : O} → E x y → E x y)
    (hi : ∀ {x y} (e : E x y), s e = t (i e))
    (law : ∀ {x y} (e : E x y), op e (i e) (hi e) = e)
    {x y : O} (p : Chain E x y) :
    zipOver s t op p (p.map i)
      ((map_congr s _ hi p).trans (map_map i t p).symm) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => exact _root_.congrArg₂ Chain.cons (law e) ih

theorem map_zipOver_right {O : Type u} {E F D R B : O → O → Type v}
    (s : {x y : O} → E x y → D x y)
    (t : {x y : O} → F x y → D x y)
    (op : {x y : O} → (e : E x y) → (f : F x y) → s e = t f → R x y)
    (b : {x y : O} → R x y → B x y) (r : {x y : O} → F x y → B x y)
    (law : ∀ {x y} (e : E x y) (f : F x y) (h : s e = t f), b (op e f h) = r f)
    {x y : O} (p : Chain E x y) (q : Chain F x y) (h : p.map s = q.map t) :
    (zipOver s t op p q h).map b = q.map r := by
  induction p with
  | nil x =>
    cases q with
    | nil => rfl
    | cons f q => cases h
  | @cons x z y e p ih =>
    cases q with
    | nil => cases h
    | @cons _ z' _ f q =>
      have hc := h
      simp only [map] at hc
      injection hc with hx hz hy he hp
      cases hz
      have he' := eq_of_heq he
      have hp' := eq_of_heq hp
      change Chain.cons (b (op e f he')) ((zipOver s t op p q hp').map b) =
        Chain.cons (r f) (q.map r)
      exact _root_.congrArg₂ Chain.cons (law e f he') (ih q hp')

/-- Alignment distributes over concatenation; this is the chain-level
interchange ingredient for horizontal and adjacent-boundary composition. -/
theorem zipOver_append {O : Type u} {E F D R : O → O → Type v}
    (s : {x y : O} → E x y → D x y)
    (t : {x y : O} → F x y → D x y)
    (op : {x y : O} → (e : E x y) → (f : F x y) → s e = t f → R x y)
    {x y z : O} (p : Chain E x y) (q : Chain F x y) (h : p.map s = q.map t)
    (p' : Chain E y z) (q' : Chain F y z) (h' : p'.map s = q'.map t) :
    zipOver s t op (p.append p') (q.append q')
      ((map_append s p p').trans ((_root_.congrArg₂ Chain.append h h').trans
        (map_append t q q').symm)) =
      (zipOver s t op p q h).append (zipOver s t op p' q' h') := by
  induction p with
  | nil x =>
    cases q with
    | nil => rfl
    | cons f q => cases h
  | @cons x v y e p ih =>
    cases q with
    | nil => cases h
    | @cons _ v' _ f q =>
      have hc := h
      simp only [map] at hc
      injection hc with hx hv hy he hp
      cases hv
      have he' := eq_of_heq he
      have hp' := eq_of_heq hp
      exact _root_.congrArg (Chain.cons (op e f he')) (ih q hp' p' q' h')

theorem zipOver_assoc {O : Type u} {E D : O → O → Type v}
    (s t : {x y : O} → E x y → D x y)
    (op : {x y : O} → (e f : E x y) → s e = t f → E x y)
    (ls : ∀ {x y} (e f : E x y) (h : s e = t f), s (op e f h) = s f)
    (lt : ∀ {x y} (e f : E x y) (h : s e = t f), t (op e f h) = t e)
    (assoc : ∀ {x y} (e f g : E x y) (h : s e = t f) (k : s f = t g),
      op (op e f h) g ((ls e f h).trans k) = op e (op f g k) (h.trans (lt f g k).symm))
    {x y : O} (p q r : Chain E x y) (h : p.map s = q.map t) (k : q.map s = r.map t) :
    zipOver s t op (zipOver s t op p q h) r
      ((map_zipOver_right s t op s s ls p q h).trans k) =
    zipOver s t op p (zipOver s t op q r k)
      (h.trans (map_zipOver_left s t op t t lt q r k).symm) := by
  induction p with
  | nil x =>
    cases q with
    | nil =>
      cases r with
      | nil => rfl
      | cons g r => cases k
    | cons f q => cases h
  | @cons x z y e p ih =>
    cases q with
    | nil => cases h
    | @cons _ z' _ f q =>
      have hc := h
      simp only [map] at hc
      injection hc with hx hz hy he hp
      cases hz
      have he' := eq_of_heq he
      have hp' := eq_of_heq hp
      cases r with
      | nil => cases k
      | @cons _ z'' _ g r =>
        have kc := k
        simp only [map] at kc
        injection kc with hx hz hy hf hq
        cases hz
        have hf' := eq_of_heq hf
        have hq' := eq_of_heq hq
        exact _root_.congrArg₂ Chain.cons (assoc e f g he' hf') (ih q r hp' hq')

/-- A label map preserving partial composition lifts to aligned chains.
Both boundary equalities are explicit, so no injectivity of the label map
or reflection of boundary equality is assumed. -/
theorem map_zipOver {O : Type u} {E F D B : O → O → Type v}
    (s t : {x y : O} → E x y → D x y)
    (s' t' : {x y : O} → F x y → B x y)
    (op : {x y : O} → (e f : E x y) → s e = t f → E x y)
    (op' : {x y : O} → (e f : F x y) → s' e = t' f → F x y)
    (f : {x y : O} → E x y → F x y)
    (law : ∀ {x y} (e d : E x y) (h : s e = t d) (h' : s' (f e) = t' (f d)),
      f (op e d h) = op' (f e) (f d) h')
    {x y : O} (p q : Chain E x y) (h : p.map s = q.map t)
    (h' : (p.map f).map s' = (q.map f).map t') :
    (zipOver s t op p q h).map f = zipOver s' t' op' (p.map f) (q.map f) h' := by
  induction p with
  | nil x =>
    cases q with
    | nil => rfl
    | cons d q => cases h
  | @cons x z y e p ih =>
    cases q with
    | nil => cases h
    | @cons _ z' _ d q =>
      have hc := h
      simp only [map] at hc
      injection hc with hx hz hy he hp
      cases hz
      have he' := eq_of_heq he
      have hp' := eq_of_heq hp
      have hd := h'
      simp only [map] at hd
      injection hd with hx hz hy hf hq
      have hf' : s' (f e) = t' (f d) := hf
      have hq' : (p.map f).map s' = (q.map f).map t' := hq
      exact _root_.congrArg₂ Chain.cons (law e d he' hf') (ih q hp' hq')

/-- Comparison of two aligned compositions, even when their boundary
carriers use different dimension expressions. No boundary reflection is needed. -/
theorem zipOver_congr {O : Type u} {E D B : O → O → Type v}
    (s t : {x y : O} → E x y → D x y)
    (s' t' : {x y : O} → E x y → B x y)
    (op : {x y : O} → (e d : E x y) → s e = t d → E x y)
    (op' : {x y : O} → (e d : E x y) → s' e = t' d → E x y)
    (law : ∀ {x y} (e d : E x y) (h : s e = t d) (h' : s' e = t' d),
      op e d h = op' e d h')
    {x y : O} (p q : Chain E x y) (h : p.map s = q.map t) (h' : p.map s' = q.map t') :
    zipOver s t op p q h = zipOver s' t' op' p q h' := by
  have hj : (p.map (fun e => e)).map s' = (q.map (fun e => e)).map t' := by
    simpa only [map_id] using h'
  have hm := map_zipOver s t s' t' op op' (fun e => e) law p q h hj
  simpa only [map_id] using hm

/-- Interchange of two partial label compositions lifts through four aligned
chains. All six composability conditions are retained explicitly. -/
theorem zipOver_interchange {O : Type u} {E D B : O → O → Type v}
    (s t : {x y : O} → E x y → D x y)
    (s' t' : {x y : O} → E x y → B x y)
    (op : {x y : O} → (e d : E x y) → s e = t d → E x y)
    (op' : {x y : O} → (e d : E x y) → s' e = t' d → E x y)
    (law : ∀ {x y} (e f g d : E x y)
      (hef : s e = t f) (hgd : s g = t d) (heg : s' e = t' g) (hfd : s' f = t' d)
      (hrow : s' (op e f hef) = t' (op g d hgd))
      (hcol : s (op' e g heg) = t (op' f d hfd)),
      op' (op e f hef) (op g d hgd) hrow = op (op' e g heg) (op' f d hfd) hcol)
    {x y : O} (p q r u : Chain E x y)
    (hpq : p.map s = q.map t) (hru : r.map s = u.map t)
    (hpr : p.map s' = r.map t') (hqu : q.map s' = u.map t')
    (hrow : (zipOver s t op p q hpq).map s' = (zipOver s t op r u hru).map t')
    (hcol : (zipOver s' t' op' p r hpr).map s = (zipOver s' t' op' q u hqu).map t) :
    zipOver s' t' op' (zipOver s t op p q hpq) (zipOver s t op r u hru) hrow =
      zipOver s t op (zipOver s' t' op' p r hpr) (zipOver s' t' op' q u hqu) hcol := by
  induction p with
  | nil x =>
    cases q with
    | cons f q => cases hpq
    | nil =>
      cases r with
      | cons g r => cases hpr
      | nil =>
        cases u with
        | cons d u => cases hru
        | nil => rfl
  | @cons x z y e p ih =>
    cases q with
    | nil => cases hpq
    | @cons _ zq _ f q =>
      have h := hpq
      simp only [map] at h
      injection h with hx hz hy he hf
      cases hz
      have hef := eq_of_heq he
      have hpq' := eq_of_heq hf
      cases r with
      | nil => cases hpr
      | @cons _ zr _ g r =>
        have h := hpr
        simp only [map] at h
        injection h with hx hz hy he hf
        cases hz
        have heg := eq_of_heq he
        have hpr' := eq_of_heq hf
        cases u with
        | nil => cases hru
        | @cons _ zu _ d u =>
          have h := hru
          simp only [map] at h
          injection h with hx hz hy he hf
          cases hz
          have hgd := eq_of_heq he
          have hru' := eq_of_heq hf
          have h := hqu
          simp only [map] at h
          injection h with hx hz hy hfd hqu'
          have hr := hrow
          change Chain.cons (s' (op e f hef)) ((zipOver s t op p q hpq').map s') =
            Chain.cons (t' (op g d hgd)) ((zipOver s t op r u hru').map t') at hr
          injection hr with hx hz hy hrh hrt
          have hc := hcol
          change Chain.cons (s (op' e g heg)) ((zipOver s' t' op' p r hpr').map s) =
            Chain.cons (t (op' f d hfd)) ((zipOver s' t' op' q u hqu').map t) at hc
          injection hc with hx hz hy hch hct
          exact _root_.congrArg₂ Chain.cons (law e f g d hef hgd heg hfd hrh hch)
            (ih q r u hpq' hru' hpr' hqu' hrt hct)

/-- If composable label grids have composable rows and columns, the same
holds for aligned chains. The outer witnesses are constructed, not assumed. -/
theorem zipOver_grid {O : Type u} {E D B : O → O → Type v}
    (s t : {x y : O} → E x y → D x y)
    (s' t' : {x y : O} → E x y → B x y)
    (op : {x y : O} → (e d : E x y) → s e = t d → E x y)
    (op' : {x y : O} → (e d : E x y) → s' e = t' d → E x y)
    (law : ∀ {x y} (e f g d : E x y)
      (hef : s e = t f) (hgd : s g = t d) (heg : s' e = t' g) (hfd : s' f = t' d),
      s' (op e f hef) = t' (op g d hgd) ∧ s (op' e g heg) = t (op' f d hfd))
    {x y : O} (p q r u : Chain E x y)
    (hpq : p.map s = q.map t) (hru : r.map s = u.map t)
    (hpr : p.map s' = r.map t') (hqu : q.map s' = u.map t') :
    (zipOver s t op p q hpq).map s' = (zipOver s t op r u hru).map t' ∧
      (zipOver s' t' op' p r hpr).map s = (zipOver s' t' op' q u hqu).map t := by
  induction p with
  | nil x =>
    cases q with
    | cons f q => cases hpq
    | nil =>
      cases r with
      | cons g r => cases hpr
      | nil =>
        cases u with
        | cons d u => cases hru
        | nil => exact ⟨rfl, rfl⟩
  | @cons x z y e p ih =>
    cases q with
    | nil => cases hpq
    | @cons _ zq _ f q =>
      have h := hpq
      simp only [map] at h
      injection h with hx hz hy he hf
      cases hz
      have hef := eq_of_heq he
      have hpq' := eq_of_heq hf
      cases r with
      | nil => cases hpr
      | @cons _ zr _ g r =>
        have h := hpr
        simp only [map] at h
        injection h with hx hz hy he hf
        cases hz
        have heg := eq_of_heq he
        have hpr' := eq_of_heq hf
        cases u with
        | nil => cases hru
        | @cons _ zu _ d u =>
          have h := hru
          simp only [map] at h
          injection h with hx hz hy he hf
          cases hz
          have hgd := eq_of_heq he
          have hru' := eq_of_heq hf
          have h := hqu
          simp only [map] at h
          injection h with hx hz hy hfd hqu'
          have heads := law e f g d hef hgd heg hfd
          have tails := ih q r u hpq' hru' hpr' hqu'
          exact ⟨_root_.congrArg₂ Chain.cons heads.1 tails.1,
            _root_.congrArg₂ Chain.cons heads.2 tails.2⟩

variable {O : Type u} {E : O → O → Type v} {F : O → O → Type w}

/-- The chain with a single edge. -/
def single {x y : O} (e : E x y) : Chain E x y := .cons e (.nil y)

theorem append_nil {x y : O} (p : Chain E x y) : p.append (.nil y) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => exact _root_.congrArg (Chain.cons e) ih

/-- Endpoint-preserving substitution of a chain for each edge. -/
def bind (f : {x y : O} → E x y → Chain F x y) {x y : O} :
    Chain E x y → Chain F x y
  | .nil x => .nil x
  | .cons e p => (f e).append (bind f p)

theorem bind_append (f : {x y : O} → E x y → Chain F x y)
    {x y z : O} (p : Chain E x y) (q : Chain E y z) :
    (p.append q).bind f = (p.bind f).append (q.bind f) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    exact (_root_.congrArg (Chain.append (f e)) (ih q)).trans (Chain.append_assoc _ _ _).symm

theorem bind_single (f : {x y : O} → E x y → Chain F x y)
    {x y : O} (e : E x y) : (single e).bind f = f e := append_nil (f e)

theorem bind_id {x y : O} (p : Chain E x y) : p.bind (fun e => single e) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => exact _root_.congrArg (Chain.cons e) ih

theorem bind_assoc {D : O → O → Type u}
    (f : {x y : O} → E x y → Chain F x y)
    (g : {x y : O} → F x y → Chain D x y) {x y : O} (p : Chain E x y) :
    (p.bind f).bind g = p.bind (fun e => (f e).bind g) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    exact (bind_append g (f e) (p.bind f)).trans
      (_root_.congrArg (Chain.append ((f e).bind g)) ih)

end Chain

namespace Chain

variable {O : Type u} {P : Type v}

/-- Relabel both vertices and edges of a composable chain. -/
def mapAlong {E : O → O → Type u} {F : P → P → Type v}
    (f : O → P) (e : {x y : O} → E x y → F (f x) (f y))
    {x y : O} : Chain E x y → Chain F (f x) (f y)
  | .nil x => .nil (f x)
  | .cons a p => .cons (e a) (mapAlong f e p)

theorem mapAlong_natural {E D : O → O → Type u} {F K : P → P → Type v}
    (f : O → P) (a : {x y : O} → E x y → D x y)
    (b : {x y : P} → F x y → K x y)
    (e : {x y : O} → E x y → F (f x) (f y))
    (d : {x y : O} → D x y → K (f x) (f y))
    (h : ∀ {x y} (t : E x y), b (e t) = d (a t))
    {x y : O} (p : Chain E x y) :
    (p.mapAlong f e).map b = (p.map a).mapAlong f d := by
  induction p with
  | nil => rfl
  | cons t p ih => exact _root_.congrArg₂ Chain.cons (h t) ih

theorem mapAlong_congr {E : O → O → Type u} {F : P → P → Type v}
    (f : O → P) (e d : {x y : O} → E x y → F (f x) (f y))
    (h : ∀ {x y} (t : E x y), e t = d t) {x y : O} (p : Chain E x y) :
    p.mapAlong f e = p.mapAlong f d := by
  induction p with
  | nil => rfl
  | cons t p ih => exact _root_.congrArg₂ Chain.cons (h t) ih

theorem mapAlong_id {E : O → O → Type u} {x y : O} (p : Chain E x y) :
    p.mapAlong (fun x => x) (fun e => e) = p := by
  induction p with
  | nil => rfl
  | cons t p ih => exact _root_.congrArg (Chain.cons t) ih

theorem mapAlong_identity_vertices {E F : O → O → Type u}
    (f : {x y : O} → E x y → F x y) {x y : O} (p : Chain E x y) :
    p.mapAlong (fun x => x) f = p.map f := by
  induction p with
  | nil => rfl
  | cons e p ih => exact _root_.congrArg (Chain.cons (f e)) ih

theorem mapAlong_append {E : O → O → Type u} {F : P → P → Type v}
    (f : O → P) (e : {x y : O} → E x y → F (f x) (f y))
    {x y z : O} (p : Chain E x y) (q : Chain E y z) :
    (p.append q).mapAlong f e = (p.mapAlong f e).append (q.mapAlong f e) := by
  induction p with
  | nil => rfl
  | cons t p ih => exact _root_.congrArg (Chain.cons (e t)) (ih q)

theorem mapAlong_zipOver {E D : O → O → Type u} {F B : P → P → Type v}
    (a : O → P) (f : {x y : O} → E x y → F (a x) (a y))
    (s t : {x y : O} → E x y → D x y)
    (s' t' : {x y : P} → F x y → B x y)
    (op : {x y : O} → (e d : E x y) → s e = t d → E x y)
    (op' : {x y : P} → (e d : F x y) → s' e = t' d → F x y)
    (law : ∀ {x y} (e d : E x y) (h : s e = t d) (h' : s' (f e) = t' (f d)),
      f (op e d h) = op' (f e) (f d) h')
    {x y : O} (p q : Chain E x y) (h : p.map s = q.map t)
    (h' : (p.mapAlong a f).map s' = (q.mapAlong a f).map t') :
    (zipOver s t op p q h).mapAlong a f =
      zipOver s' t' op' (p.mapAlong a f) (q.mapAlong a f) h' := by
  induction p with
  | nil x =>
    cases q with
    | nil => rfl
    | cons d q => cases h
  | @cons x z y e p ih =>
    cases q with
    | nil => cases h
    | @cons _ z' _ d q =>
      have hc := h
      simp only [map] at hc
      injection hc with hx hz hy he hp
      cases hz
      have he' := eq_of_heq he
      have hp' := eq_of_heq hp
      have hd := h'
      simp only [mapAlong, map] at hd
      injection hd with hx hz hy hf hq
      have hf' : s' (f e) = t' (f d) := hf
      have hq' : (p.mapAlong a f).map s' = (q.mapAlong a f).map t' := hq
      exact _root_.congrArg₂ Chain.cons (law e d he' hf') (ih q hp' hq')

theorem mapAlong_comp {Q : Type w} {E : O → O → Type u}
    {F : P → P → Type v} {D : Q → Q → Type w}
    (f : O → P) (g : P → Q)
    (e : {x y : O} → E x y → F (f x) (f y))
    (d : {x y : P} → F x y → D (g x) (g y)) {x y : O} (p : Chain E x y) :
    (p.mapAlong f e).mapAlong g d = p.mapAlong (fun x => g (f x)) (fun t => d (e t)) := by
  induction p with
  | nil => rfl
  | cons t p ih => exact _root_.congrArg (Chain.cons (d (e t))) ih

end Chain

namespace Chain

theorem packed_eq_heq {Q : Type u} {D : Q → Q → Type u}
    {a b c d : Q} (p : Chain D a b) (q : Chain D c d)
    (h : (⟨a, b, p⟩ : Σ x y, Chain D x y) = ⟨c, d, q⟩) : HEq p q := by
  injection h with hac hpq
  cases hac
  have hh := eq_of_heq hpq
  injection hh with hbd hpq

theorem packed_eq_of_heq {Q : Type u} {D : Q → Q → Type u}
    {a b c d : Q} (p : Chain D a b) (q : Chain D c d)
    (ha : a = c) (hb : b = d) (h : HEq p q) :
    (⟨a, b, p⟩ : Σ x y, Chain D x y) = ⟨c, d, q⟩ := by
  cases ha
  cases hb
  cases h
  rfl

theorem cons_heq_components {Q : Type u} {D : Q → Q → Type u}
    {x y z x' y' z' : Q} (a : D x y) (p : Chain D y z)
    (b : D x' y') (q : Chain D y' z') (hx : x = x') (hz : z = z')
    (h : HEq (Chain.cons a p) (Chain.cons b q)) :
    y = y' ∧ HEq a b ∧ HEq p q := by
  cases hx
  cases hz
  have he := eq_of_heq h
  injection he with _ hy _ hab hpq
  exact ⟨hy, hab, hpq⟩

theorem cons_heq_of_components {Q : Type u} {D : Q → Q → Type u}
    {x y z x' y' z' : Q} (a : D x y) (p : Chain D y z)
    (b : D x' y') (q : Chain D y' z') (hx : x = x') (hy : y = y') (hz : z = z')
    (ha : HEq a b) (hp : HEq p q) : HEq (Chain.cons a p) (Chain.cons b q) := by
  cases hx
  cases hy
  cases hz
  cases ha
  cases hp
  rfl

theorem nil_not_heq_cons {Q : Type u} {D : Q → Q → Type u}
    {x x' y' z' : Q} (b : D x' y') (q : Chain D y' z')
    (hx : x = x') (hz : x = z') : ¬ HEq (Chain.nil x : Chain D x x) (Chain.cons b q) := by
  cases hx
  cases hz
  intro h
  have he := eq_of_heq h
  cases he

/-- Match chains whose vertex sets differ. Internal matching vertices are
derived from the equality of relabelled chains, not supplied separately. -/
noncomputable def zipAlong {O P Q : Type u}
    {E : O → O → Type u} {F : P → P → Type u} {D : Q → Q → Type u}
    (s : O → Q) (t : P → Q)
    (se : {x y : O} → E x y → D (s x) (s y))
    (te : {x y : P} → F x y → D (t x) (t y))
    (R : {p : O × P // s p.1 = t p.2} → {p : O × P // s p.1 = t p.2} → Type u)
    (op : ∀ {a b : {p : O × P // s p.1 = t p.2}},
      (e : E a.val.1 b.val.1) → (f : F a.val.2 b.val.2) → HEq (se e) (te f) → R a b)
    {x y : O} {x' y' : P} (p : Chain E x y) (q : Chain F x' y')
    (hx : s x = t x') (hy : s y = t y')
    (h : HEq (p.mapAlong s se) (q.mapAlong t te)) :
    Chain R ⟨(x, x'), hx⟩ ⟨(y, y'), hy⟩ := by
  induction p generalizing x' y' with
  | nil x =>
    cases q with
    | nil => exact .nil _
    | cons f q => exact False.elim (nil_not_heq_cons (te f) (q.mapAlong t te) hx hy h)
  | @cons x z y e p ih =>
    cases q with
    | nil =>
        exact False.elim (nil_not_heq_cons (se e) (p.mapAlong s se) hx.symm hy.symm (HEq.symm h))
    | @cons x' z' y' f q =>
      have hc := cons_heq_components (se e) (p.mapAlong s se) (te f) (q.mapAlong t te) hx hy h
      exact .cons (op (a := ⟨(x, x'), hx⟩) (b := ⟨(z, z'), hc.1⟩) e f hc.2.1)
        (ih q hc.1 hy hc.2.2)

theorem zipAlong_left {O P Q : Type u}
    {E : O → O → Type u} {F : P → P → Type u} {D : Q → Q → Type u}
    (s : O → Q) (t : P → Q)
    (se : {x y : O} → E x y → D (s x) (s y))
    (te : {x y : P} → F x y → D (t x) (t y))
    (R : {p : O × P // s p.1 = t p.2} → {p : O × P // s p.1 = t p.2} → Type u)
    (op : ∀ {a b : {p : O × P // s p.1 = t p.2}},
      (e : E a.val.1 b.val.1) → (f : F a.val.2 b.val.2) → HEq (se e) (te f) → R a b)
    (left : ∀ {a b}, R a b → E a.val.1 b.val.1)
    (law : ∀ {a b} (e : E a.val.1 b.val.1) (f : F a.val.2 b.val.2) h,
      left (op (a := a) (b := b) e f h) = e)
    {x y : O} {x' y' : P} (p : Chain E x y) (q : Chain F x' y')
    (hx : s x = t x') (hy : s y = t y')
    (h : HEq (p.mapAlong s se) (q.mapAlong t te)) :
    (zipAlong s t se te R op p q hx hy h).mapAlong (fun a => a.val.1) left = p := by
  induction p generalizing x' y' with
  | nil x =>
    cases q with
    | nil => rfl
    | cons f q => exact False.elim (nil_not_heq_cons (te f) (q.mapAlong t te) hx hy h)
  | @cons x z y e p ih =>
    cases q with
    | nil =>
        exact False.elim (nil_not_heq_cons (se e) (p.mapAlong s se) hx.symm hy.symm (HEq.symm h))
    | @cons x' z' y' f q =>
      have hc := cons_heq_components (se e) (p.mapAlong s se) (te f) (q.mapAlong t te) hx hy h
      change Chain.cons (left (op (a := ⟨(x, x'), hx⟩) (b := ⟨(z, z'), hc.1⟩) e f hc.2.1))
        ((zipAlong s t se te R op p q hc.1 hy hc.2.2).mapAlong (fun a => a.val.1) left) = _
      exact _root_.congrArg₂ Chain.cons
        (law (a := ⟨(x, x'), hx⟩) (b := ⟨(z, z'), hc.1⟩) e f hc.2.1) (ih q hc.1 hy hc.2.2)

theorem zipAlong_right {O P Q : Type u}
    {E : O → O → Type u} {F : P → P → Type u} {D : Q → Q → Type u}
    (s : O → Q) (t : P → Q)
    (se : {x y : O} → E x y → D (s x) (s y))
    (te : {x y : P} → F x y → D (t x) (t y))
    (R : {p : O × P // s p.1 = t p.2} → {p : O × P // s p.1 = t p.2} → Type u)
    (op : ∀ {a b : {p : O × P // s p.1 = t p.2}},
      (e : E a.val.1 b.val.1) → (f : F a.val.2 b.val.2) → HEq (se e) (te f) → R a b)
    (right : ∀ {a b}, R a b → F a.val.2 b.val.2)
    (law : ∀ {a b} (e : E a.val.1 b.val.1) (f : F a.val.2 b.val.2) h,
      right (op (a := a) (b := b) e f h) = f)
    {x y : O} {x' y' : P} (p : Chain E x y) (q : Chain F x' y')
    (hx : s x = t x') (hy : s y = t y')
    (h : HEq (p.mapAlong s se) (q.mapAlong t te)) :
    (zipAlong s t se te R op p q hx hy h).mapAlong (fun a => a.val.2) right = q := by
  induction p generalizing x' y' with
  | nil x =>
    cases q with
    | nil => rfl
    | cons f q => exact False.elim (nil_not_heq_cons (te f) (q.mapAlong t te) hx hy h)
  | @cons x z y e p ih =>
    cases q with
    | nil =>
        exact False.elim (nil_not_heq_cons (se e) (p.mapAlong s se) hx.symm hy.symm (HEq.symm h))
    | @cons x' z' y' f q =>
      have hc := cons_heq_components (se e) (p.mapAlong s se) (te f) (q.mapAlong t te) hx hy h
      change Chain.cons (right (op (a := ⟨(x, x'), hx⟩) (b := ⟨(z, z'), hc.1⟩) e f hc.2.1))
        ((zipAlong s t se te R op p q hc.1 hy hc.2.2).mapAlong (fun a => a.val.2) right) = _
      exact _root_.congrArg₂ Chain.cons
        (law (a := ⟨(x, x'), hx⟩) (b := ⟨(z, z'), hc.1⟩) e f hc.2.1) (ih q hc.1 hy hc.2.2)

/-- Two relabellings jointly determine a chain when they jointly determine
its vertices and each of its labels. -/
theorem mapAlong_joint_injective {O P Q : Type u}
    {E : O → O → Type u} {F : P → P → Type u} {D : Q → Q → Type u}
    (s : O → P) (t : O → Q)
    (se : {x y : O} → E x y → F (s x) (s y))
    (te : {x y : O} → E x y → D (t x) (t y))
    (hv : ∀ x y, s x = s y → t x = t y → x = y)
    (he : ∀ {x y} (a b : E x y), se a = se b → te a = te b → a = b)
    {x y : O} (p q : Chain E x y)
    (hs : p.mapAlong s se = q.mapAlong s se)
    (ht : p.mapAlong t te = q.mapAlong t te) : p = q := by
  induction p with
  | nil x =>
    cases q with
    | nil => rfl
    | cons b q => cases hs
  | @cons x z y a p ih =>
    cases q with
    | nil => cases hs
    | @cons _ z' _ b q =>
      have h₁ := cons_heq_components (se a) (p.mapAlong s se) (se b) (q.mapAlong s se)
        rfl rfl (heq_of_eq hs)
      have h₂ := cons_heq_components (te a) (p.mapAlong t te) (te b) (q.mapAlong t te)
        rfl rfl (heq_of_eq ht)
      have hz := hv z z' h₁.1 h₂.1
      cases hz
      exact _root_.congrArg₂ Chain.cons (he a b (eq_of_heq h₁.2.1) (eq_of_heq h₂.2.1))
        (ih q (eq_of_heq h₁.2.2) (eq_of_heq h₂.2.2))

/-- A specified segmentation after relabelling lifts to an actual
segmentation of the original chain. No injectivity of the label map is used. -/
theorem split_mapAlong {O P : Type u} {E : O → O → Type u} {F : P → P → Type u}
    (f : O → P) (e : {x y : O} → E x y → F (f x) (f y))
    {a b c : P} (q : Chain F a b) (r : Chain F b c)
    {x z : O} (p : Chain E x z) (hx : f x = a) (hz : f z = c)
    (h : HEq (p.mapAlong f e) (q.append r)) :
    ∃ y : O, ∃ p₁ : Chain E x y, ∃ p₂ : Chain E y z,
      f y = b ∧ p₁.append p₂ = p ∧ HEq (p₁.mapAlong f e) q ∧ HEq (p₂.mapAlong f e) r := by
  induction q generalizing x z with
  | nil a =>
    refine ⟨x, .nil x, p, hx, rfl, ?_, h⟩
    exact packed_eq_heq _ _
      (_root_.congrArg (fun a => (⟨a, a, Chain.nil a⟩ : Σ x y, Chain F x y)) hx)
  | @cons a d b v q ih =>
    cases p with
    | nil x => exact False.elim (nil_not_heq_cons v (q.append r) hx hz h)
    | @cons x w z u p =>
      have hc := cons_heq_components (e u) (p.mapAlong f e) v (q.append r) hx hz h
      obtain ⟨y, p₁, p₂, hy, hp, h₁, h₂⟩ := ih r p hc.1 hz hc.2.2
      refine ⟨y, .cons u p₁, p₂, hy, _root_.congrArg (Chain.cons u) hp, ?_, h₂⟩
      exact cons_heq_of_components (e u) (p₁.mapAlong f e) v q hx hc.1 hy hc.2.1 h₁

/-- A segmentation of a fixed original chain is determined by its
relabelled prefix, even if relabelling identifies vertices or labels. -/
theorem split_mapAlong_unique {O P : Type u} {E : O → O → Type u} {F : P → P → Type u}
    (f : O → P) (e : {x y : O} → E x y → F (f x) (f y))
    {x y y' z : O} (p₁ : Chain E x y) (p₂ : Chain E y z)
    (q₁ : Chain E x y') (q₂ : Chain E y' z)
    (hy : f y = f y') (hs : HEq (p₁.mapAlong f e) (q₁.mapAlong f e))
    (h : p₁.append p₂ = q₁.append q₂) :
    y = y' ∧ HEq p₁ q₁ ∧ HEq p₂ q₂ := by
  induction p₁ generalizing y' with
  | nil x =>
    cases q₁ with
    | nil => exact ⟨rfl, HEq.rfl, heq_of_eq h⟩
    | cons b q => exact False.elim (nil_not_heq_cons (e b) (q.mapAlong f e) rfl hy hs)
  | @cons x w y a p ih =>
    cases q₁ with
    | nil => exact False.elim (nil_not_heq_cons (e a) (p.mapAlong f e) rfl hy.symm (HEq.symm hs))
    | @cons _ w' y' b q =>
      have hc := cons_heq_components a (p.append p₂) b (q.append q₂) rfl rfl (heq_of_eq h)
      have hw := hc.1
      cases hw
      have hm := cons_heq_components (e a) (p.mapAlong f e) (e b) (q.mapAlong f e)
        rfl hy hs
      obtain ⟨hy', hp, hq⟩ := ih p₂ q q₂ hy hm.2.2 (eq_of_heq hc.2.2)
      cases hy'
      exact ⟨rfl, heq_of_eq (_root_.congrArg₂ Chain.cons (eq_of_heq hc.2.1) (eq_of_heq hp)), hq⟩

/-- Lift an entire nested-chain segmentation through relabelling. Empty
inner chains are retained as explicit segments in the resulting outer chain. -/
theorem lift_bind_mapAlong {O P : Type u} {E : O → O → Type u} {F : P → P → Type u}
    (f : O → P) (e : {x y : O} → E x y → F (f x) (f y))
    {a b : P} (q : Chain (fun x y => Chain F x y) a b)
    {x z : O} (p : Chain E x z) (hx : f x = a) (hz : f z = b)
    (h : HEq (p.mapAlong f e) (q.bind (fun r => r))) :
    ∃ r : Chain (fun x y => Chain E x y) x z,
      r.bind (fun s => s) = p ∧
      HEq (r.mapAlong f (fun s => s.mapAlong f e)) q := by
  induction q generalizing x z with
  | nil a =>
    cases p with
    | nil x =>
      refine ⟨.nil x, rfl, ?_⟩
      exact packed_eq_heq _ _
        (_root_.congrArg (fun a => (⟨a, a, Chain.nil a⟩ : Σ x y,
          Chain (fun x y => Chain F x y) x y)) hx)
    | cons a p =>
        exact False.elim (nil_not_heq_cons (e a) (p.mapAlong f e) hx.symm hz.symm (HEq.symm h))
  | @cons a c b v q ih =>
    obtain ⟨y, p₁, p₂, hy, hp, h₁, h₂⟩ := split_mapAlong f e v (q.bind (fun r => r)) p hx hz h
    obtain ⟨r, hr, hq⟩ := ih p₂ hy hz h₂
    refine ⟨.cons p₁ r, (_root_.congrArg (Chain.append p₁) hr).trans hp, ?_⟩
    exact cons_heq_of_components (p₁.mapAlong f e)
      (r.mapAlong f (fun s => s.mapAlong f e)) v q hx hy hz h₁ hq

/-- Flattening and outer-chain relabelling jointly determine a nested
chain. In particular, empty segments cannot disappear from the lift. -/
theorem bind_mapAlong_joint_injective {O P : Type u}
    {E : O → O → Type u} {F : P → P → Type u}
    (f : O → P) (e : {x y : O} → E x y → F (f x) (f y))
    {x z : O} (p q : Chain (fun x y => Chain E x y) x z)
    (hb : p.bind (fun r => r) = q.bind (fun r => r))
    (hm : p.mapAlong f (fun r => r.mapAlong f e) = q.mapAlong f (fun r => r.mapAlong f e)) :
    p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q => cases hm
  | @cons x y z a p ih =>
    cases q with
    | nil => cases hm
    | @cons _ y' _ b q =>
      have hc := cons_heq_components (D := fun x y => Chain F x y) (a.mapAlong f e)
        (p.mapAlong (F := fun x y => Chain F x y) f (fun {x y} (r : Chain E x y) => r.mapAlong
          (F := F) f e))
        (b.mapAlong f e) (q.mapAlong (F := fun x y => Chain F x y) f
          (fun {x y} (r : Chain E x y) => r.mapAlong (F := F) f e))
        rfl rfl (heq_of_eq hm)
      have hs := split_mapAlong_unique f e a (p.bind (fun r => r)) b (q.bind (fun r => r))
        hc.1 hc.2.1 hb
      have hy := hs.1
      cases hy
      exact _root_.congrArg₂ Chain.cons (eq_of_heq hs.2.1)
        (ih q (eq_of_heq hs.2.2) (eq_of_heq hc.2.2))

/-- The chain multiplication square has unique lifts under arbitrary
vertex and edge relabelling. This is the segmentation ingredient for the
globular multiplication proof, not that all-dimensional proof itself. -/
theorem bind_cartesian {O P : Type u} {E : O → O → Type u} {F : P → P → Type u}
    (f : O → P) (e : {x y : O} → E x y → F (f x) (f y))
    {x z : O} (p : Chain E x z)
    (q : Chain (fun a b => Chain F a b) (f x) (f z))
    (h : p.mapAlong f e = q.bind (fun r => r)) :
    ∃! r : Chain (fun x y => Chain E x y) x z,
      r.bind (fun s => s) = p ∧ r.mapAlong f (fun s => s.mapAlong f e) = q := by
  obtain ⟨r, hr, hq⟩ := lift_bind_mapAlong f e q p rfl rfl (heq_of_eq h)
  refine ⟨r, ⟨hr, eq_of_heq hq⟩, ?_⟩
  intro s hs
  exact bind_mapAlong_joint_injective f e s r (hs.1.trans hr.symm)
    (hs.2.trans (eq_of_heq hq).symm)

/-- Reflect a labelwise retraction from a relabelled chain. The target
chain may have different vertices; matching endpoints are supplied per label. -/
theorem map_retract_of_mapAlong {O P : Type u}
    {E : O → O → Type u} {F D : P → P → Type u}
    (f : O → P) (e : {x y : O} → E x y → F (f x) (f y))
    (j : {x y : P} → D x y → F x y) (r : {x y : O} → E x y → E x y)
    (law : ∀ {x y : O} {a b : P} (p : E x y) (q : D a b),
      f x = a → f y = b → HEq (e p) (j q) → r p = p)
    {x y : O} {a b : P} (p : Chain E x y) (q : Chain D a b)
    (hx : f x = a) (hy : f y = b) (h : HEq (p.mapAlong f e) (q.map j)) :
    p.map r = p := by
  induction p generalizing a b with
  | nil => rfl
  | @cons x z y p ps ih =>
    cases q with
    | nil =>
        exact False.elim (nil_not_heq_cons (e p) (ps.mapAlong f e) hx.symm hy.symm (HEq.symm h))
    | @cons a c b q qs =>
      have hc := cons_heq_components (e p) (ps.mapAlong f e) (j q) (qs.map j) hx hy h
      exact _root_.congrArg₂ Chain.cons (law p q hx hc.1 hc.2.1) (ih qs hc.1 hy hc.2.2)

/-- Assemble labelwise lifts into a chain lift, retaining the original
source vertices and the prescribed target labels. -/
theorem lift_mapAlong_square {O P : Type u}
    {E R : O → O → Type u} {F D : P → P → Type u}
    (f : O → P) (e : {x y : O} → E x y → F (f x) (f y))
    (j : {x y : P} → D x y → F x y)
    (left : {x y : O} → R x y → E x y)
    (right : {x y : O} → R x y → D (f x) (f y))
    (lift : ∀ {x y : O} {a b : P} (p : E x y) (q : D a b),
      f x = a → f y = b → HEq (e p) (j q) →
      ∃ r : R x y, left r = p ∧ HEq (right r) q)
    {x y : O} {a b : P} (p : Chain E x y) (q : Chain D a b)
    (hx : f x = a) (hy : f y = b) (h : HEq (p.mapAlong f e) (q.map j)) :
    ∃ r : Chain R x y, r.map left = p ∧ HEq (r.mapAlong f right) q := by
  induction p generalizing a b with
  | nil x =>
    cases q with
    | nil =>
      refine ⟨.nil x, rfl, ?_⟩
      exact packed_eq_heq _ _
        (_root_.congrArg (fun a => (⟨a, a, Chain.nil a⟩ : Σ x y, Chain D x y)) hx)
    | cons q qs => exact False.elim (nil_not_heq_cons (j q) (qs.map j) hx hy h)
  | @cons x z y p ps ih =>
    cases q with
    | nil =>
        exact False.elim (nil_not_heq_cons (e p) (ps.mapAlong f e) hx.symm hy.symm (HEq.symm h))
    | @cons a c b q qs =>
      have hc := cons_heq_components (e p) (ps.mapAlong f e) (j q) (qs.map j) hx hy h
      obtain ⟨r, hr, hs⟩ := lift p q hx hc.1 hc.2.1
      obtain ⟨rs, hrl, hrs⟩ := ih qs hc.1 hy hc.2.2
      exact ⟨.cons r rs, _root_.congrArg₂ Chain.cons hr hrl,
        cons_heq_of_components (right r) (rs.mapAlong f right) q qs hx hc.1 hy hs hrs⟩

end Chain
end ComputationalPaths.Path.OmegaFoundations
