/-
# Étale Cohomology Basics

This module formalizes the foundations of étale cohomology in the
computational paths framework. We define étale maps, the étale site,
sheaves on the étale site, étale cohomology groups, and the comparison
with singular cohomology.

## Mathematical Background

Étale cohomology, introduced by Grothendieck, is an algebraic substitute
for singular cohomology that works over arbitrary base fields:

1. **Étale maps**: smooth, unramified morphisms of finite presentation
2. **Étale site**: the category of étale maps over X with the étale topology
3. **Sheaves**: functors on the étale site satisfying descent
4. **Étale cohomology**: derived functors of global sections
5. **Comparison**: for varieties over ℂ, étale ≅ singular (with finite coefficients)

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `EtaleMap` | Étale morphism data |
| `EtaleSite` | The étale site of a scheme |
| `EtaleSheaf` | Sheaf on the étale site |
| `EtaleCohomology` | Étale cohomology groups |
| `ComparisonTheorem` | Étale vs singular cohomology |
| `etaleId`, `etale_comp_is_etale` | Identities and composites are étale |
| `dual_not_unramified` | The dual numbers `ℤ → ℤ[ε]` are ramified |
| `constantSheaf` | Functions to `A` form a sheaf |
| `EtaleSheaf.sections_empty` | A sheaf has one section over the empty type, so a constant presheaf is not a sheaf |

Smooth and unramified are the infinitesimal lifting conditions: lifts through a square-zero
extension exist, and there is at most one.  Finiteness is finite presentation
(`FinitePresentation`): finitely many generators and finitely many relations.  Finite type
alone would not be enough over a ring that is not noetherian.

The sheaves here are sheaves on types with jointly surjective families as covers.  They are
not linked to the étale maps of rings, and the cohomology, comparison and base change
records are interfaces.

## References

- Milne, "Étale Cohomology"
- SGA 4, "Théorie des Topos et Cohomologie Étale"
- Grothendieck, "Sur quelques points d'algèbre homologique"
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Algebra.GroupStructures
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace EtaleCohomology

universe u

/-! ## Rings and Algebras

We need ring/algebra data to define étale maps.
-/

/-- Commutative ring data. -/
structure CRingData (R : Type u) where
  /-- Zero. -/
  zero : R
  /-- One. -/
  one : R
  /-- Addition. -/
  add : R → R → R
  /-- Multiplication. -/
  mul : R → R → R
  /-- Negation. -/
  neg : R → R
  /-- Add assoc. -/
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  /-- Add comm. -/
  add_comm : ∀ a b, add a b = add b a
  /-- Add zero. -/
  add_zero : ∀ a, add a zero = a
  /-- Add neg. -/
  add_neg : ∀ a, add a (neg a) = zero
  /-- Mul assoc. -/
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  /-- Mul comm. -/
  mul_comm : ∀ a b, mul a b = mul b a
  /-- Mul one. -/
  mul_one : ∀ a, mul a one = a
  /-- Distributivity. -/
  distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Algebra homomorphism. -/
structure AlgHom {R S : Type u} (RR : CRingData R) (RS : CRingData S) where
  /-- Underlying function. -/
  toFun : R → S
  /-- Preserves one. -/
  map_one : toFun RR.one = RS.one
  /-- Preserves addition. -/
  map_add : ∀ a b, toFun (RR.add a b) = RS.add (toFun a) (toFun b)
  /-- Preserves multiplication. -/
  map_mul : ∀ a b, toFun (RR.mul a b) = RS.mul (toFun a) (toFun b)

/-- Homomorphisms with the same function are equal. -/
theorem AlgHom.ext {R S : Type u} {RR : CRingData R} {RS : CRingData S}
    {f g : AlgHom RR RS} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  obtain rfl := funext h
  rfl

/-- The identity homomorphism. -/
def AlgHom.id {R : Type u} (RR : CRingData R) : AlgHom RR RR where
  toFun := fun x => x
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-- The composite `g ∘ f`. -/
def AlgHom.comp {R S T : Type u} {RR : CRingData R} {RS : CRingData S} {RT : CRingData T}
    (g : AlgHom RS RT) (f : AlgHom RR RS) : AlgHom RR RT where
  toFun := fun x => g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]

/-! ## Étale Maps -/

/-- A square-zero extension: a surjection `B → C` whose kernel has square zero. -/
structure SquareZero {B C : Type u} {RB : CRingData B} {RC : CRingData C}
    (q : AlgHom RB RC) : Prop where
  surjective : ∀ c, ∃ b, q.toFun b = c
  square_zero : ∀ a b, q.toFun a = RC.zero → q.toFun b = RC.zero → RB.mul a b = RB.zero

/-- A lift of `h : S → C` through `q : B → C` that extends `g : R → B`. -/
structure IsLift {R S B C : Type u} {RR : CRingData R} {RS : CRingData S}
    {RB : CRingData B} {RC : CRingData C} (f : AlgHom RR RS) (q : AlgHom RB RC)
    (g : AlgHom RR RB) (h : AlgHom RS RC) (l : AlgHom RS RB) : Prop where
  left : ∀ r, l.toFun (f.toFun r) = g.toFun r
  right : ∀ s, q.toFun (l.toFun s) = h.toFun s

/-- Smoothness: lifts through square-zero extensions exist. -/
def IsSmooth {R S : Type u} {RR : CRingData R} {RS : CRingData S} (f : AlgHom RR RS) : Prop :=
  ∀ (B C : Type u) (RB : CRingData B) (RC : CRingData C) (q : AlgHom RB RC),
    SquareZero q → ∀ (g : AlgHom RR RB) (h : AlgHom RS RC),
      (∀ r, q.toFun (g.toFun r) = h.toFun (f.toFun r)) → ∃ l, IsLift f q g h l

/-- Unramifiedness: there is at most one lift through a square-zero extension.  This says
that the module of Kähler differentials is zero. -/
def IsUnramified {R S : Type u} {RR : CRingData R} {RS : CRingData S} (f : AlgHom RR RS) :
    Prop :=
  ∀ (B C : Type u) (RB : CRingData B) (RC : CRingData C) (q : AlgHom RB RC),
    SquareZero q → ∀ (g : AlgHom RR RB) (h : AlgHom RS RC) (l l' : AlgHom RS RB),
      IsLift f q g h l → IsLift f q g h l' → l = l'

/-- The list `gens` generates `S` as an algebra over the image of `f`. -/
def Generates {R S : Type u} {RR : CRingData R} {RS : CRingData S} (f : AlgHom RR RS)
    (gens : List S) : Prop :=
  ∀ P : S → Prop, (∀ r, P (f.toFun r)) → (∀ s, s ∈ gens → P s) →
    (∀ a b, P a → P b → P (RS.add a b)) → (∀ a b, P a → P b → P (RS.mul a b)) → ∀ s, P s

/-- Polynomial expressions with coefficients in `R` and variables in `G`. -/
inductive AlgTerm (R : Type u) (G : Type) : Type u where
  | coeff : R → AlgTerm R G
  | gen : G → AlgTerm R G
  | add : AlgTerm R G → AlgTerm R G → AlgTerm R G
  | mul : AlgTerm R G → AlgTerm R G → AlgTerm R G

/-- The value of an expression in an algebra, for given values of the variables. -/
def AlgTerm.eval {R S : Type u} {G : Type} (RS : CRingData S) (f : R → S) (v : G → S) :
    AlgTerm R G → S
  | .coeff r => f r
  | .gen x => v x
  | .add a b => RS.add (a.eval RS f v) (b.eval RS f v)
  | .mul a b => RS.mul (a.eval RS f v) (b.eval RS f v)

/-- Replace each coefficient by an expression and each variable by an expression. -/
def AlgTerm.bind {R S : Type u} {G H : Type} (c : S → AlgTerm R H) (x : G → AlgTerm R H) :
    AlgTerm S G → AlgTerm R H
  | .coeff s => c s
  | .gen g => x g
  | .add a b => .add (a.bind c x) (b.bind c x)
  | .mul a b => .mul (a.bind c x) (b.bind c x)

theorem AlgTerm.eval_bind {R S T : Type u} {G H : Type} (RT : CRingData T) (f : R → T)
    (v : H → T) (c : S → AlgTerm R H) (x : G → AlgTerm R H) (t : AlgTerm S G) :
    (t.bind c x).eval RT f v =
      t.eval RT (fun s => (c s).eval RT f v) (fun g => (x g).eval RT f v) := by
  induction t with
  | coeff _ => rfl
  | gen _ => rfl
  | add _ _ ih₁ ih₂ => simp only [AlgTerm.bind, AlgTerm.eval, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [AlgTerm.bind, AlgTerm.eval, ih₁, ih₂]

/-- A homomorphism can be applied to the values. -/
theorem AlgHom.map_eval {R S T : Type u} {G : Type} {RS : CRingData S} {RT : CRingData T}
    (l : AlgHom RS RT) (f : R → S) (v : G → S) (t : AlgTerm R G) :
    l.toFun (t.eval RS f v) = t.eval RT (fun r => l.toFun (f r)) (fun g => l.toFun (v g)) := by
  induction t with
  | coeff _ => rfl
  | gen _ => rfl
  | add _ _ ih₁ ih₂ => simp only [AlgTerm.eval, l.map_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [AlgTerm.eval, l.map_mul, ih₁, ih₂]

/-- A finite presentation of `S` over `R`: finitely many generators, finitely many
relations between them that hold in `S`, and a homomorphism from `S` for every choice of
values that satisfies the relations. -/
structure FinitePresentation {R S : Type u} {RR : CRingData R} {RS : CRingData S}
    (f : AlgHom RR RS) where
  /-- Names of the generators. -/
  Gen : Type
  /-- There are finitely many. -/
  names : List Gen
  names_complete : ∀ x, x ∈ names
  /-- The generators in `S`. -/
  val : Gen → S
  /-- Every element is a polynomial in the generators. -/
  generates : ∀ s, ∃ t : AlgTerm R Gen, t.eval RS f.toFun val = s
  /-- The relations. -/
  rels : List (AlgTerm R Gen × AlgTerm R Gen)
  /-- They hold in `S`. -/
  rels_hold : ∀ r ∈ rels, r.1.eval RS f.toFun val = r.2.eval RS f.toFun val
  /-- They imply every other relation. -/
  extend : ∀ (T : Type u) (RT : CRingData T) (g : AlgHom RR RT) (v : Gen → T),
    (∀ r ∈ rels, r.1.eval RT g.toFun v = r.2.eval RT g.toFun v) →
      ∃ l : AlgHom RS RT, (∀ r, l.toFun (f.toFun r) = g.toFun r) ∧ ∀ x, l.toFun (val x) = v x

/-- The identity needs no generators and no relations. -/
def FinitePresentation.id {R : Type u} (RR : CRingData R) :
    FinitePresentation (AlgHom.id RR) where
  Gen := Empty
  names := []
  names_complete := fun x => x.elim
  val := fun x => x.elim
  generates := fun s => ⟨.coeff s, rfl⟩
  rels := []
  rels_hold := fun _ h => nomatch h
  extend := fun _ _ g _ _ => ⟨g, fun _ => rfl, fun x => x.elim⟩

/-- Composites of finitely presented maps are finitely presented. -/
noncomputable def FinitePresentation.comp {R S T : Type u} {RR : CRingData R}
    {RS : CRingData S} {RT : CRingData T} {f : AlgHom RR RS} {g : AlgHom RS RT}
    (Q : FinitePresentation g) (P : FinitePresentation f) : FinitePresentation (g.comp f) :=
  let lift : AlgTerm R P.Gen → AlgTerm R (P.Gen ⊕ Q.Gen) := AlgTerm.bind .coeff fun x => .gen (.inl x)
  let expand : AlgTerm S Q.Gen → AlgTerm R (P.Gen ⊕ Q.Gen) :=
    AlgTerm.bind (fun s => lift (P.generates s).choose) fun x => .gen (.inr x)
  have lift_eval : ∀ {U : Type u} (RU : CRingData U) (a : R → U) (v : P.Gen ⊕ Q.Gen → U)
      (t : AlgTerm R P.Gen), (lift t).eval RU a v = t.eval RU a (fun x => v (.inl x)) :=
    fun RU a v t => AlgTerm.eval_bind RU a v _ _ t
  -- If `l` extends the values on `P.Gen`, then `expand t` has the value of `t` along `l`.
  have expand_eval : ∀ {U : Type u} (RU : CRingData U) (a : R → U) (v : P.Gen ⊕ Q.Gen → U)
      (l : AlgHom RS RU), (∀ r, l.toFun (f.toFun r) = a r) →
      (∀ x, l.toFun (P.val x) = v (.inl x)) → ∀ t : AlgTerm S Q.Gen,
      (expand t).eval RU a v = t.eval RU l.toFun (fun x => v (.inr x)) := by
    intro U RU a v l ha hv t
    have hc : (fun s => (lift (P.generates s).choose).eval RU a v) = l.toFun := by
      funext s
      have h := _root_.congrArg l.toFun (P.generates s).choose_spec
      rw [l.map_eval, funext ha, funext hv] at h
      exact (lift_eval RU a v _).trans h
    refine (AlgTerm.eval_bind RU a v _ _ t).trans ?_
    rw [hc]
    rfl
  { Gen := P.Gen ⊕ Q.Gen
    names := P.names.map .inl ++ Q.names.map .inr
    names_complete := by
      rintro (x | x)
      · exact List.mem_append_left _ (List.mem_map_of_mem (P.names_complete x))
      · exact List.mem_append_right _ (List.mem_map_of_mem (Q.names_complete x))
    val := Sum.elim (fun x => g.toFun (P.val x)) Q.val
    generates := by
      intro s
      obtain ⟨t, ht⟩ := Q.generates s
      exact ⟨expand t, (expand_eval RT _ _ g (fun _ => rfl) (fun _ => rfl) t).trans ht⟩
    rels := P.rels.map (fun r => (lift r.1, lift r.2)) ++
      Q.rels.map (fun r => (expand r.1, expand r.2))
    rels_hold := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        have h := _root_.congrArg g.toFun (P.rels_hold q hq)
        rw [g.map_eval, g.map_eval] at h
        exact (lift_eval RT _ (Sum.elim (fun x => g.toFun (P.val x)) Q.val) q.1).trans
          (h.trans (lift_eval RT _ (Sum.elim (fun x => g.toFun (P.val x)) Q.val) q.2).symm)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact (expand_eval RT _ _ g (fun _ => rfl) (fun _ => rfl) q.1).trans
          ((Q.rels_hold q hq).trans
            (expand_eval RT _ (Sum.elim (fun x => g.toFun (P.val x)) Q.val) g (fun _ => rfl)
              (fun _ => rfl) q.2).symm)
    extend := by
      intro U RU a v hv
      obtain ⟨l, hl, hlv⟩ := P.extend U RU a (fun x => v (.inl x)) (by
        intro q hq
        have h := hv _ (List.mem_append_left _ (List.mem_map_of_mem hq))
        exact (lift_eval RU _ v q.1).symm.trans (h.trans (lift_eval RU _ v q.2)))
      obtain ⟨m, hm, hmv⟩ := Q.extend U RU l (fun x => v (.inr x)) (by
        intro q hq
        have h := hv _ (List.mem_append_right _ (List.mem_map_of_mem hq))
        exact (expand_eval RU _ v l hl hlv q.1).symm.trans
          (h.trans (expand_eval RU _ v l hl hlv q.2)))
      refine ⟨m, fun r => (hm _).trans (hl r), ?_⟩
      rintro (x | x)
      · exact (hm _).trans (hlv x)
      · exact hmv x }

/-- An étale map: smooth, unramified and of finite presentation. -/
structure EtaleMap where
  /-- Source ring. -/
  sourceRing : Type u
  /-- Target ring. -/
  targetRing : Type u
  /-- Source ring structure. -/
  sourceStr : CRingData sourceRing
  /-- Target ring structure. -/
  targetStr : CRingData targetRing
  /-- The ring map. -/
  map : AlgHom sourceStr targetStr
  /-- Smoothness. -/
  smooth : IsSmooth map
  /-- Unramifiedness. -/
  unramified : IsUnramified map
  /-- Generators of the target. -/
  generators : List targetRing
  /-- The generators generate. -/
  finite_type : Generates map generators
  /-- The map is of finite presentation. -/
  presentation : FinitePresentation map

/-- The identity map is étale. -/
def etaleId (R : Type u) (RR : CRingData R) : EtaleMap where
  sourceRing := R
  targetRing := R
  sourceStr := RR
  targetStr := RR
  map := AlgHom.id RR
  smooth := fun _ _ _ _ _ _ g _ hg => ⟨g, fun _ => rfl, hg⟩
  unramified := fun _ _ _ _ _ _ _ _ _ _ hl hl' =>
    AlgHom.ext fun s => (hl.left s).trans (hl'.left s).symm
  generators := []
  finite_type := fun _ hf _ _ _ s => hf s
  presentation := .id RR

/-- Composites of smooth maps are smooth. -/
theorem IsSmooth.comp {R S T : Type u} {RR : CRingData R} {RS : CRingData S}
    {RT : CRingData T} {f : AlgHom RR RS} {g : AlgHom RS RT} (hg : IsSmooth g)
    (hf : IsSmooth f) : IsSmooth (g.comp f) := by
  intro B C RB RC q hq a h sq
  obtain ⟨l, hl⟩ := hf B C RB RC q hq a (h.comp g) sq
  obtain ⟨m, hm⟩ := hg B C RB RC q hq l h hl.right
  exact ⟨m, fun r => (hm.left _).trans (hl.left r), hm.right⟩

/-- Composites of unramified maps are unramified. -/
theorem IsUnramified.comp {R S T : Type u} {RR : CRingData R} {RS : CRingData S}
    {RT : CRingData T} {f : AlgHom RR RS} {g : AlgHom RS RT} (hg : IsUnramified g)
    (hf : IsUnramified f) : IsUnramified (g.comp f) := by
  intro B C RB RC q hq a h l l' hl hl'
  have e : l.comp g = l'.comp g :=
    hf B C RB RC q hq a (h.comp g) _ _ ⟨hl.left, fun s => hl.right _⟩
      ⟨hl'.left, fun s => hl'.right _⟩
  refine hg B C RB RC q hq (l.comp g) h l l' ⟨fun _ => rfl, hl.right⟩ ⟨fun s => ?_, hl'.right⟩
  rw [e]
  rfl

/-- Composites of maps of finite type are of finite type. -/
theorem Generates.comp {R S T : Type u} {RR : CRingData R} {RS : CRingData S}
    {RT : CRingData T} {f : AlgHom RR RS} {g : AlgHom RS RT} {l : List S} {m : List T}
    (hg : Generates g m) (hf : Generates f l) :
    Generates (g.comp f) (l.map g.toFun ++ m) := by
  intro P hP hgens hadd hmul
  refine hg P (hf (fun s => P (g.toFun s)) hP (fun s hs => ?_) (fun a b ha hb => ?_)
    fun a b ha hb => ?_) (fun s hs => hgens s (List.mem_append_right _ hs)) hadd hmul
  · exact hgens _ (List.mem_append_left _ (List.mem_map_of_mem hs))
  · show P (g.toFun (RS.add a b))
    rw [g.map_add]
    exact hadd _ _ ha hb
  · show P (g.toFun (RS.mul a b))
    rw [g.map_mul]
    exact hmul _ _ ha hb

/-- Composites of étale maps are étale. -/
noncomputable def etale_comp_is_etale {R S T : Type u} (RR : CRingData R) (RS : CRingData S)
    (RT : CRingData T) (f : AlgHom RR RS) (g : AlgHom RS RT)
    (hf : IsSmooth f ∧ IsUnramified f) (hg : IsSmooth g ∧ IsUnramified g)
    (l : List S) (m : List T) (hl : Generates f l) (hm : Generates g m)
    (P : FinitePresentation f) (Q : FinitePresentation g) : EtaleMap where
  sourceRing := R
  targetRing := T
  sourceStr := RR
  targetStr := RT
  map := g.comp f
  smooth := hg.1.comp hf.1
  unramified := hg.2.comp hf.2
  generators := l.map g.toFun ++ m
  finite_type := hm.comp hl
  presentation := Q.comp P

/-- Two lifts along an étale map agree, as a computational path. -/
noncomputable def EtaleMap.lift_path (e : EtaleMap) {B C : Type u} {RB : CRingData B}
    {RC : CRingData C} {q : AlgHom RB RC} (hq : SquareZero q) {g : AlgHom e.sourceStr RB}
    {h : AlgHom e.targetStr RC} {l l' : AlgHom e.targetStr RB} (hl : IsLift e.map q g h l)
    (hl' : IsLift e.map q g h l') (s : e.targetRing) : Path (l.toFun s) (l'.toFun s) :=
  Path.stepChain (_root_.congrArg (fun k => k.toFun s)
    (e.unramified B C RB RC q hq g h l l' hl hl'))

/-! ### A ramified map -/

/-- The ring of integers. -/
def intRing : CRingData Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  distrib := Int.mul_add

/-- The dual numbers `ℤ[ε]`: the pair `(a, b)` is `a + b ε`, with `ε² = 0`. -/
def dualRing : CRingData (Int × Int) where
  zero := (0, 0)
  one := (1, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  mul := fun x y => (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
  neg := fun x => (-x.1, -x.2)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  add_comm := fun a b => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  add_zero := fun a => Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_neg := fun a => Prod.ext (Int.add_right_neg _) (Int.add_right_neg _)
  mul_assoc := fun a b c => Prod.ext (Int.mul_assoc _ _ _) (by dsimp only; ring)
  mul_comm := fun a b => Prod.ext (Int.mul_comm _ _) (by dsimp only; ring)
  mul_one := fun a => Prod.ext (Int.mul_one _) (by dsimp only; ring)
  distrib := fun a b c => Prod.ext (Int.mul_add _ _ _) (by dsimp only; ring)

/-- The inclusion `ℤ → ℤ[ε]`. -/
def dualInclusion : AlgHom intRing dualRing where
  toFun := fun n => (n, 0)
  map_one := rfl
  map_add := fun _ _ => Prod.ext rfl (Int.add_zero 0).symm
  map_mul := fun a b => Prod.ext rfl (by show (0 : Int) = a * 0 + 0 * b; ring)

/-- The map `ℤ[ε] → ℤ` with `ε ↦ 0`. -/
def dualReduction : AlgHom dualRing intRing where
  toFun := fun x => x.1
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

theorem dualReduction_squareZero : SquareZero dualReduction where
  surjective := fun c => ⟨(c, 0), rfl⟩
  square_zero := fun a b ha hb => by
    have ha' : a.1 = 0 := ha
    have hb' : b.1 = 0 := hb
    show (a.1 * b.1, a.1 * b.2 + a.2 * b.1) = ((0 : Int), (0 : Int))
    rw [ha', hb']
    exact Prod.ext (by ring) (by ring)

/-- `ℤ → ℤ[ε]` is ramified: the identity and `ε ↦ 0` are two lifts of the reduction. -/
theorem dual_not_unramified : ¬ IsUnramified dualInclusion := by
  intro h
  have e := h _ _ _ _ dualReduction dualReduction_squareZero dualInclusion dualReduction
    (AlgHom.id dualRing) (dualInclusion.comp dualReduction)
    ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩
  have e' : ((0 : Int), (1 : Int)) = (0, 0) :=
    _root_.congrArg (fun k : AlgHom dualRing dualRing => k.toFun ((0 : Int), (1 : Int))) e
  exact absurd e' (by decide)

/-! ## Étale Site -/

/-- A scheme (abstract data). -/
structure SchemeData where
  /-- The underlying topological space (set of points). -/
  points : Type u
  /-- The structure sheaf ring at each point. -/
  localRing : points → Type u
  /-- Ring structure at each point. -/
  localRingStr : (p : points) → CRingData (localRing p)

/-- An étale cover of a scheme: a family of étale maps that jointly surject. -/
structure EtaleCover.{u_1, u_2} (X : SchemeData.{u_1}) where
  /-- Index set for the cover. -/
  index : Type u
  /-- Each cover element gives an étale map to X. -/
  maps : index → EtaleMap.{u_2}
  /-- The points of each member. -/
  pointsOver : index → Type u
  /-- The map on points. -/
  proj : (i : index) → pointsOver i → X.points
  /-- The members are jointly surjective. -/
  surjective : ∀ p : X.points, ∃ i v, proj i v = p

/-- The étale site of a scheme X. -/
structure EtaleSite (X : SchemeData) where
  /-- Objects: étale maps to X. -/
  objects : Type u
  /-- Morphisms between étale maps. -/
  morphisms : objects → objects → Type u
  /-- Identity morphism. -/
  id : (a : objects) → morphisms a a
  /-- Composition. -/
  comp : {a b c : objects} → morphisms a b → morphisms b c → morphisms a c
  /-- Left identity. -/
  id_comp : {a b : objects} → (f : morphisms a b) → Path (comp (id a) f) f
  /-- Right identity. -/
  comp_id : {a b : objects} → (f : morphisms a b) → Path (comp f (id b)) f
  /-- Associativity. -/
  assoc : {a b c d : objects} → (f : morphisms a b) → (g : morphisms b c) →
    (h : morphisms c d) → Path (comp (comp f g) h) (comp f (comp g h))
  /-- Coverings. -/
  coverings : objects → Type u

/-! ## Sheaves on the Étale Site -/

/-- A presheaf on the étale site. -/
structure EtalePresheaf (X : SchemeData) where
  /-- Sections over each étale open. -/
  sections : (U : Type u) → Type u
  /-- Restriction maps. -/
  restrict : {U V : Type u} → (V → U) → sections U → sections V

/-- An abelian group (data). -/
structure AbelianGroupData (A : Type u) where
  /-- Zero. -/
  zero : A
  /-- Addition. -/
  add : A → A → A
  /-- Negation. -/
  neg : A → A
  /-- Associativity. -/
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  /-- Commutativity. -/
  add_comm : ∀ a b, add a b = add b a
  /-- Left identity. -/
  zero_add : ∀ a, add zero a = a
  /-- Left inverse. -/
  neg_add : ∀ a, add (neg a) a = zero

/-- A family of maps to `U` that is jointly surjective. -/
def JointlySurjective {ι U : Type u} {V : ι → Type u} (f : (i : ι) → V i → U) : Prop :=
  ∀ x, ∃ i v, f i v = x

/-- An étale sheaf of abelian groups. -/
structure EtaleSheaf (X : SchemeData) where
  /-- Sections over each object of the étale site. -/
  sections : (U : Type u) → Type u
  /-- Group structure on sections. -/
  groupStr : (U : Type u) → AbelianGroupData (sections U)
  /-- Restriction maps. -/
  restrict : {U V : Type u} → (V → U) → sections U → sections V
  /-- Restriction preserves zero. -/
  restrict_zero : {U V : Type u} → (f : V → U) →
    restrict f (groupStr U).zero = (groupStr V).zero
  /-- Restriction preserves sums. -/
  restrict_add : {U V : Type u} → (f : V → U) → ∀ s t,
    restrict f ((groupStr U).add s t) = (groupStr V).add (restrict f s) (restrict f t)
  /-- Restriction along the identity. -/
  restrict_id : {U : Type u} → ∀ s : sections U, restrict (fun x => x) s = s
  /-- Restriction along a composite. -/
  restrict_comp : {U V W : Type u} → (f : V → U) → (g : W → V) → ∀ s,
    restrict (fun w => f (g w)) s = restrict g (restrict f s)
  /-- Locality: sections that agree on a cover are equal. -/
  locality : {ι U : Type u} → {V : ι → Type u} → (f : (i : ι) → V i → U) →
    JointlySurjective f → ∀ s t, (∀ i, restrict (f i) s = restrict (f i) t) → s = t
  /-- Gluing: sections that agree on overlaps come from one section. -/
  gluing : {ι U : Type u} → {V : ι → Type u} → (f : (i : ι) → V i → U) →
    JointlySurjective f → ∀ s : (i : ι) → sections (V i),
    (∀ (i j : ι) (W : Type u) (a : W → V i) (b : W → V j),
      (∀ w, f i (a w) = f j (b w)) → restrict a (s i) = restrict b (s j)) →
    ∃ t, ∀ i, restrict (f i) t = s i

/-- The constant sheaf with value A.  Its sections are functions to A. -/
def constantSheaf (X : SchemeData) (A : Type u) (AG : AbelianGroupData A) :
    EtaleSheaf X where
  sections := fun U => U → A
  groupStr := fun U =>
    { zero := fun _ => AG.zero
      add := fun s t x => AG.add (s x) (t x)
      neg := fun s x => AG.neg (s x)
      add_assoc := fun _ _ _ => funext fun _ => AG.add_assoc _ _ _
      add_comm := fun _ _ => funext fun _ => AG.add_comm _ _
      zero_add := fun _ => funext fun _ => AG.zero_add _
      neg_add := fun _ => funext fun _ => AG.neg_add _ }
  restrict := fun f s x => s (f x)
  restrict_zero := fun _ => rfl
  restrict_add := fun _ _ _ => rfl
  restrict_id := fun _ => rfl
  restrict_comp := fun _ _ _ => rfl
  locality := fun f hf s t h => funext fun x => by
    obtain ⟨i, v, rfl⟩ := hf x
    exact congrFun (h i) v
  gluing := fun {ι U V} f hf s h => by
    refine ⟨fun x => s (hf x).choose (hf x).choose_spec.choose, fun i => funext fun v => ?_⟩
    exact congrFun (h _ i PUnit (fun _ => (hf (f i v)).choose_spec.choose) (fun _ => v)
      fun _ => (hf (f i v)).choose_spec.choose_spec) PUnit.unit

/-- A sheaf has only one section over the empty type. -/
theorem EtaleSheaf.sections_empty {X : SchemeData} (F : EtaleSheaf X)
    (s t : F.sections PEmpty) : s = t :=
  F.locality (ι := PEmpty) (V := fun _ => PEmpty) (fun _ x => x) (fun x => x.elim) s t
    fun i => i.elim

/-- The computational path between two sections over the empty type. -/
noncomputable def EtaleSheaf.sections_empty_path {X : SchemeData} (F : EtaleSheaf X)
    (s t : F.sections PEmpty) : Path s t :=
  Path.stepChain (F.sections_empty s t)

/-- The presheaf with the integers as sections over every type is not a sheaf. -/
theorem constant_int_not_sheaf (X : SchemeData) (F : EtaleSheaf X) :
    F.sections ≠ fun _ => Int := by
  intro h
  have key : ∀ T : Type, T = Int → ¬ ∀ s t : T, s = t := by
    rintro _ rfl h'
    exact absurd (h' 0 1) (by decide)
  exact key _ (congrFun h PEmpty) F.sections_empty

/-! ## Étale Cohomology Groups -/

/-- Étale cohomology groups H^n_ét(X, F). -/
structure EtaleCohomologyGroups (X : SchemeData) (F : EtaleSheaf X) where
  /-- The cohomology group in degree n. -/
  group : Nat → Type u
  /-- Group structure at each degree. -/
  groupStr : (n : Nat) → AbelianGroupData (group n)
  /-- H⁰ = global sections. -/
  h0_is_global : group 0 → F.sections X.points
  /-- Global sections → H⁰. -/
  global_to_h0 : F.sections X.points → group 0
  /-- Round trip on H⁰. -/
  h0_left : ∀ x, Path (global_to_h0 (h0_is_global x)) x
  /-- Round trip on global sections. -/
  h0_right : ∀ s, Path (h0_is_global (global_to_h0 s)) s

/-- Long exact sequence in étale cohomology from a short exact sequence of sheaves. -/
structure EtaleLES.{u_1, u_2, u_3, u_4} (X : SchemeData.{u_1}) where
  /-- Sheaf F'. -/
  sheafF' : EtaleSheaf X
  /-- Sheaf F. -/
  sheafF : EtaleSheaf X
  /-- Sheaf F''. -/
  sheafF'' : EtaleSheaf X
  /-- Cohomology of each sheaf. -/
  cohomF' : EtaleCohomologyGroups.{u_2, _} X sheafF'
  cohomF : EtaleCohomologyGroups.{u_3, _} X sheafF
  cohomF'' : EtaleCohomologyGroups.{u_4, _} X sheafF''
  /-- Connecting homomorphism. -/
  connecting : (n : Nat) → cohomF''.group n → cohomF'.group (n + 1)
  /-- The map induced by F' → F. -/
  include' : (n : Nat) → cohomF'.group n → cohomF.group n
  /-- The map induced by F → F''. -/
  project : (n : Nat) → cohomF.group n → cohomF''.group n
  /-- The three maps are homomorphisms. -/
  connecting_add : ∀ n a b, connecting n ((cohomF''.groupStr n).add a b) =
    (cohomF'.groupStr (n + 1)).add (connecting n a) (connecting n b)
  include_add : ∀ n a b, include' n ((cohomF'.groupStr n).add a b) =
    (cohomF.groupStr n).add (include' n a) (include' n b)
  project_add : ∀ n a b, project n ((cohomF.groupStr n).add a b) =
    (cohomF''.groupStr n).add (project n a) (project n b)
  /-- Exactness at H^n(F). -/
  exact_middle : ∀ n y, project n y = (cohomF''.groupStr n).zero ↔ ∃ x, include' n x = y
  /-- Exactness at H^n(F''). -/
  exact_right : ∀ n z, connecting n z = (cohomF'.groupStr (n + 1)).zero ↔
    ∃ y, project n y = z
  /-- Exactness at H^(n+1)(F'). -/
  exact_left : ∀ n x, include' (n + 1) x = (cohomF.groupStr (n + 1)).zero ↔
    ∃ z, connecting n z = x

/-! ## Comparison with Singular Cohomology -/

/-- Singular cohomology data (for complex varieties). -/
structure SingularCohomologyData where
  /-- The space. -/
  space : Type u
  /-- Cohomology groups. -/
  group : Nat → Type u
  /-- Group structure. -/
  groupStr : (n : Nat) → AbelianGroupData (group n)

/-- Comparison theorem (Artin): for a smooth variety over ℂ with finite
    coefficients, H^n_ét(X, ℤ/l) ≅ H^n_sing(X(ℂ), ℤ/l). -/
structure ComparisonTheorem.{u_1, u_2, u_3} where
  /-- The scheme. -/
  scheme : SchemeData.{u_1}
  /-- The étale sheaf (constant with finite coefficients). -/
  etaleSheaf : EtaleSheaf scheme
  /-- Étale cohomology. -/
  etaleCohom : EtaleCohomologyGroups.{u_2, _} scheme etaleSheaf
  /-- Singular cohomology. -/
  singularCohom : SingularCohomologyData.{u_3}
  /-- The comparison map. -/
  compare : (n : Nat) → etaleCohom.group n → singularCohom.group n
  /-- The inverse. -/
  compareInv : (n : Nat) → singularCohom.group n → etaleCohom.group n
  /-- Round-trip (Path-witnessed). -/
  left_inv : (n : Nat) → ∀ x, Path (compareInv n (compare n x)) x
  /-- Round-trip (Path-witnessed). -/
  right_inv : (n : Nat) → ∀ y, Path (compare n (compareInv n y)) y

/-! ## Proper Base Change -/

/-- Proper base change theorem: for a proper morphism f : X → S and a
    torsion sheaf F, the base change map is an isomorphism. -/
structure ProperBaseChange.{u_1, u_2, u_3, u_4} where
  /-- Base scheme S. -/
  base : SchemeData.{u_1}
  /-- Total scheme X. -/
  total : SchemeData.{u_2}
  /-- The morphism f : X → S on points. -/
  map : total.points → base.points
  /-- The torsion sheaf F on X. -/
  sheaf : EtaleSheaf.{u_3, _} total
  /-- Higher direct images R^q f_* F. -/
  higherDirectImage : (q : Nat) → EtaleSheaf.{u_4, _} base
  /-- The stalk of R^q f_* F at a point of S. -/
  stalk : Nat → base.points → Type u
  /-- The cohomology of F on the fibre over a point of S. -/
  fibreCohomology : Nat → base.points → Type u
  /-- The base change map. -/
  baseChange : (q : Nat) → (s : base.points) → stalk q s → fibreCohomology q s
  /-- The inverse of the base change map. -/
  baseChangeInv : (q : Nat) → (s : base.points) → fibreCohomology q s → stalk q s
  /-- Round trip on the stalk. -/
  left_inv : ∀ q s x, Path (baseChangeInv q s (baseChange q s x)) x
  /-- Round trip on the cohomology of the fibre. -/
  right_inv : ∀ q s y, Path (baseChange q s (baseChangeInv q s y)) y

/-- Proper base change: every class on a fibre comes from exactly one element of the
stalk. -/
theorem proper_base_change (P : ProperBaseChange) (q : Nat) (s : P.base.points)
    (y : P.fibreCohomology q s) :
    ∃ x, P.baseChange q s x = y ∧ ∀ x', P.baseChange q s x' = y → x' = x := by
  refine ⟨P.baseChangeInv q s y, (P.right_inv q s y).toEq, fun x' h => ?_⟩
  rw [← h]
  exact (P.left_inv q s x').toEq.symm

/-! ## Galois Cohomology Connection -/

/-- For a field k, H^n_ét(Spec k, F) = H^n(Gal(k̄/k), F(k̄)). -/
structure GaloisCohomology where
  /-- The field (as a ring). -/
  field : Type u
  fieldStr : CRingData field
  /-- The absolute Galois group. -/
  galoisGroup : Type u
  /-- Group multiplication. -/
  galMul : galoisGroup → galoisGroup → galoisGroup
  /-- Étale cohomology of Spec k. -/
  etaleCohom : (n : Nat) → Type u
  /-- Galois cohomology. -/
  galCohom : (n : Nat) → Type u
  /-- The comparison isomorphism. -/
  compare : (n : Nat) → etaleCohom n → galCohom n
  /-- Inverse. -/
  compareInv : (n : Nat) → galCohom n → etaleCohom n
  /-- Path-witnessed round-trip. -/
  left_inv : (n : Nat) → ∀ x, Path (compareInv n (compare n x)) x
  /-- Path-witnessed round-trip. -/
  right_inv : (n : Nat) → ∀ y, Path (compare n (compareInv n y)) y

end EtaleCohomology
end Homotopy
end Path
end ComputationalPaths
