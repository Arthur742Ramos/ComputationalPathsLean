/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Derivation
import ComputationalPaths.Path.Homotopy.TwoComplex.Words
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# The group of discs

A disc at `v` is a derivation from a loop at `v` to `refl v`, up to equality and up to the
groupoid laws on its loop.  Such a derivation is what a van Kampen diagram for the loop
shows.  The discs at `v` form a group `Disc X v`.

* `Disc.rim`: the loop of a disc, as a word in the free group on all edges.
* `Disc.central`: a disc whose loop is trivial commutes with every disc.
* `Disc.eq_one_of_commutator`: a product of commutators of discs whose loop is trivial is
  the trivial disc.  The loops of discs form a subgroup of a free group, which is free by the
  Nielsen-Schreier theorem.  So the group of discs is the product of this subgroup and the
  centre that the discs with trivial loop form.
* `disc g d`: the disc that a derivation `d` from `p` to `q` gives at the start of a path `g`
  to the start of `p`.  `disc_trans` and the lemmas after it compute it.
* `of_disc_congr`: up to commutators `disc g d` depends only on the arrow of `g`.

In the usual language `Disc X v` is the free crossed module of the presentation.
-/

namespace ComputationalPaths

open TypedPath

universe u

namespace TwoComplex

variable {X : TwoComplex.{u}} {u v w x : X.graph.Vertex}

open Hom₂

/-- Derivations from a loop to `refl v` are the same disc if they agree up to groupoid laws. -/
def discSetoid (X : TwoComplex.{u}) (v : X.graph.Vertex) :
    Setoid (Σ p : BasePath X.graph v v, Hom₂ X p (.refl v)) where
  r a b := Sim a.2 b.2
  iseqv := ⟨fun a => .rfl a.2, .sym, .tr⟩

/-- Discs at `v`: derivations from a loop at `v` to `refl v`, up to equality and groupoid laws. -/
def Disc (X : TwoComplex.{u}) (v : X.graph.Vertex) : Type u := Quotient (discSetoid X v)

namespace Disc

/-- The disc of a derivation. -/
def mk {p : BasePath X.graph v v} (d : Hom₂ X p (.refl v)) : Disc X v :=
  Quotient.mk (discSetoid X v) ⟨p, d⟩

theorem mk_eq_iff {p q : BasePath X.graph v v} {d : Hom₂ X p (.refl v)}
    {e : Hom₂ X q (.refl v)} : mk d = mk e ↔ Sim d e :=
  ⟨fun h => Quotient.exact (s := discSetoid X v) h,
    fun h => Quotient.sound (s := discSetoid X v) h⟩

theorem ind {P : Disc X v → Prop} (h : ∀ p (d : Hom₂ X p (.refl v)), P (mk d)) (a : Disc X v) :
    P a := Quotient.ind (fun a => h a.1 a.2) a

/-- The product joins two discs at `v`. -/
def mul : Disc X v → Disc X v → Disc X v :=
  Quotient.lift₂ (fun a b => mk ((a.2 ⊙ b.2) ⬝ law (.refl_trans _))) fun _ _ _ _ h k =>
    mk_eq_iff.2 (.trans (.hcomp h k) (.rfl _))

/-- The trivial disc. -/
def one : Disc X v := mk (Hom₂.one (.refl v))

theorem mul_mk {p q : BasePath X.graph v v} (d : Hom₂ X p (.refl v)) (e : Hom₂ X q (.refl v)) :
    mul (mk d) (mk e) = mk ((d ⊙ e) ⬝ law (.refl_trans _)) := rfl

theorem mul_assoc' (a b c : Disc X v) : mul (mul a b) c = mul a (mul b c) := by
  induction a using ind with | _ p d =>
  induction b using ind with | _ q e =>
  induction c using ind with | _ r f =>
  refine mk_eq_iff.2 ((Sim.trans_law _ _).tr (.tr ?_ (Sim.trans_law _ _).sym))
  exact (Sim.hcomp (.trans_law _ _) (.rfl f)).tr
    ((Sim.assoc d e f).tr (.hcomp (.rfl d) (Sim.trans_law _ _).sym))

theorem one_mul' (a : Disc X v) : mul one a = a := by
  induction a using ind with | _ p d =>
  exact mk_eq_iff.2 ((Sim.trans_law _ _).tr (.one_hcomp d))

theorem mul_one' (a : Disc X v) : mul a one = a := by
  induction a using ind with | _ p d =>
  exact mk_eq_iff.2 ((Sim.trans_law _ _).tr (.hcomp_one d))

theorem exists_inv_mul (a : Disc X v) : ∃ b, mul b a = one := by
  induction a using ind with | _ p d =>
  refine ⟨mk (d.inv ⬝ law (by base_law)), mk_eq_iff.2 ?_⟩
  refine (Sim.trans_law _ _).tr ((Sim.hcomp (.trans_law _ _) (.rfl d)).tr ?_)
  refine (Sim.trans_law _ (.symm_trans _)).sym.tr ?_
  rw [nat_symm_trans]
  exact .law _ _ (.symm_trans p)

/-- Discs form a group. -/
noncomputable instance : Group (Disc X v) where
  mul := mul
  one := one
  inv a := (exists_inv_mul a).choose
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  inv_mul_cancel a := (exists_inv_mul a).choose_spec

theorem mk_mul_mk {p q : BasePath X.graph v v} (d : Hom₂ X p (.refl v)) (e : Hom₂ X q (.refl v)) :
    mk d * mk e = mk ((d ⊙ e) ⬝ law (.refl_trans _)) := rfl

theorem one_def : (1 : Disc X v) = mk (Hom₂.one (.refl v)) := rfl

/-- A derivation that uses only groupoid laws gives the trivial disc. -/
theorem mk_law {p : BasePath X.graph v v} (h : BaseEq p (.refl v)) :
    mk (law h : Hom₂ X p _) = 1 := mk_eq_iff.2 (.law _ _ h)

/-! ## The loop of a disc -/

/-- The loop of a disc, as a word in the free group on all edges. -/
noncomputable def rim : Disc X v →* FreeGroup X.graph.Edges :=
  MonoidHom.mk' (Quotient.lift (fun a => a.1.word) fun _ _ ⟨h, _⟩ => h.word_eq) fun a b => by
    induction a using ind with | _ p d =>
    induction b using ind with | _ q e =>
    rfl

@[simp] theorem rim_mk {p : BasePath X.graph v v} (d : Hom₂ X p (.refl v)) :
    rim (mk d) = p.word := rfl

/-- A disc whose loop is trivial comes from a derivation of `refl v = refl v`. -/
theorem exists_of_rim_eq_one {a : Disc X v} (h : rim a = 1) :
    ∃ d : Hom₂ X (.refl v) (.refl v), a = mk d := by
  induction a using ind with | _ p d =>
  have h : BaseEq p (.refl v) := baseEq_iff_word.2 h
  exact ⟨law h.sym ⬝ d, mk_eq_iff.2 (Sim.law_trans _ _).sym⟩

/-- **Discs with trivial loop are central.** -/
theorem central {a : Disc X v} (h : rim a = 1) (b : Disc X v) : a * b = b * a := by
  obtain ⟨d, rfl⟩ := exists_of_rim_eq_one h
  induction b using ind with | _ q e =>
  refine mk_eq_iff.2 ((Sim.trans_law _ _).tr (.tr ?_ (Sim.trans_law _ _).sym))
  rw [hcomp_eq' d e, hcomp_eq e d]
  exact .trans ((Sim.one_hcomp e).tr (Sim.hcomp_one e).sym)
    ((Sim.hcomp_one d).tr (Sim.one_hcomp d).sym)

/-- **The key step.**  A product of commutators of discs whose loop is trivial is trivial. -/
theorem eq_one_of_commutator {a : Disc X v} (ha : a ∈ commutator (Disc X v)) (h : rim a = 1) :
    a = 1 := by
  -- The loops of discs form a free group, so `rim` has a section `σ` on them.
  let N := (rim (X := X) (v := v)).range
  let b := IsFreeGroup.basis N
  let σ : N →* Disc X v := b.lift fun i => (b i).2.choose
  have hσ : ∀ n : N, rim (σ n) = n := fun n => by
    refine DFunLike.congr_fun (f := rim.comp σ) (g := N.subtype) (b.ext_hom _ _ fun i => ?_) n
    simpa [σ] using (b i).2.choose_spec
  -- `a ↦ a * (σ (rim a))⁻¹` is a homomorphism to the discs with trivial loop.
  let Z := (rim (X := X) (v := v)).ker
  let ρ : Disc X v →* Z := MonoidHom.mk'
    (fun a => ⟨a * (σ (rim.rangeRestrict a))⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hσ]; exact mul_inv_cancel _⟩) fun a b => by
    have hz : rim (b * (σ (rim.rangeRestrict b))⁻¹) = 1 := by
      rw [map_mul, map_inv, hσ]; exact mul_inv_cancel _
    refine Subtype.ext ?_
    change a * b * (σ (rim.rangeRestrict (a * b)))⁻¹ =
      a * (σ (rim.rangeRestrict a))⁻¹ * (b * (σ (rim.rangeRestrict b))⁻¹)
    rw [mul_assoc a (σ _)⁻¹, ← central hz, map_mul, map_mul, mul_inv_rev]
    simp only [mul_assoc]
  let _ : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun x y => Subtype.ext (central x.2 y) }
  have hρ : ρ a = 1 := Group.Abelianization.commutator_le_ker ρ ha
  have e : a * (σ (rim.rangeRestrict a))⁻¹ = 1 := congrArg Subtype.val hρ
  have e' : rim.rangeRestrict a = 1 := Subtype.ext h
  rwa [e', map_one, inv_one, mul_one] at e

end Disc

/-! ## Discs from derivations -/

open Disc

/-- Walk along `g`, use `d` and walk back: the disc of a derivation `d` from `p` to `q`. -/
def disc (g : BasePath X.graph u v) {p q : BasePath X.graph v w} (d : Hom₂ X p q) : Disc X u :=
  .mk (((one g ⊙ d) ⊙ one (g.trans q).symm) ⬝ law (.trans_symm _))

variable (g : BasePath X.graph u v) {p q r : BasePath X.graph v w}

theorem rim_disc (d : Hom₂ X p q) : rim (disc g d) = g.word * p.word * q.word⁻¹ * g.word⁻¹ := by
  simp [disc, BasePath.word, mul_assoc]

theorem disc_congr {g g' : BasePath X.graph u v} (h : BaseEq g g') (d : Hom₂ X p q) :
    disc g d = disc g' d :=
  mk_eq_iff.2 (.trans (.hcomp (.hcomp (.law _ _ h) (.rfl d)) (.law _ _ (by
    exact .symm_congr (.trans_congr h (.rfl q))))) (.law _ _ (by
    exact .trans_congr (.trans_congr h (.rfl q)) (.symm_congr (.trans_congr h (.rfl q))))))

@[simp] theorem disc_law (h : BaseEq p q) : disc g (law h : Hom₂ X p q) = 1 := by
  simp only [disc, law_hcomp_law, law_trans_law, mk_law]

theorem disc_trans (d : Hom₂ X p q) (e : Hom₂ X q r) : disc g (d ⬝ e) = disc g d * disc g e := by
  refine mk_eq_iff.2 ((Sim.trans_law _ _).tr (.tr ?_ (Sim.trans_law _ _).sym))
  refine .tr ?_ (Sim.hcomp (.trans_law _ _) (.trans_law _ _)).sym
  have h : (one g ⊙ (d ⬝ e)) ⊙ one (g.trans r).symm =
      ((one g ⊙ d) ⊙ one (g.trans r).symm) ⬝ ((one g ⊙ e) ⊙ one (g.trans r).symm) := by
    rw [← interchange, trans_one, ← interchange, trans_one]
  rw [h, hcomp_eq ((one g ⊙ d) ⊙ _)]
  refine .trans ?_ (Sim.one_hcomp' (.trans_symm _) _).sym
  refine .tr ?_ (Sim.assoc _ _ _).sym
  rw [law_hcomp_law]
  exact .hcomp (.rfl _) (.law _ _ (by base_law))

@[simp] theorem disc_symm (d : Hom₂ X p q) : disc g d.symm = (disc g d)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← disc_trans, symm_trans, disc_law]

theorem disc_hcomp_one (d : Hom₂ X p q) (s : BasePath X.graph w x) :
    disc g (d ⊙ one s) = disc g d := by
  refine mk_eq_iff.2 ((Sim.trans_law _ _).tr (.tr ?_ (Sim.trans_law _ _).sym))
  refine (Sim.hcomp (Sim.assoc _ _ _).sym (.rfl _)).tr ((Sim.assoc _ _ _).tr ?_)
  rw [law_hcomp_law]
  exact .hcomp (.rfl _) (.law _ _ (by base_law))

theorem disc_one_hcomp (s : BasePath X.graph u v) {g : BasePath X.graph x u} (d : Hom₂ X p q) :
    disc g (one s ⊙ d) = disc (g.trans s) d := by
  refine mk_eq_iff.2 ((Sim.trans_law _ _).tr (.tr ?_ (Sim.trans_law _ _).sym))
  refine .hcomp ((Sim.assoc _ _ _).sym.tr ?_) (.law _ _ (by base_law))
  rw [law_hcomp_law]
  exact .rfl _

theorem disc_hcomp {p' q' : BasePath X.graph w x} (d : Hom₂ X p q) (e : Hom₂ X p' q') :
    disc g (d ⊙ e) = disc g d * disc (g.trans q) e := by
  rw [hcomp_eq, disc_trans, disc_hcomp_one, disc_one_hcomp]

theorem disc_hcomp' {p' q' : BasePath X.graph w x} (d : Hom₂ X p q) (e : Hom₂ X p' q') :
    disc g (d ⊙ e) = disc (g.trans p) e * disc g d := by
  rw [hcomp_eq', disc_trans, disc_hcomp_one, disc_one_hcomp]

theorem disc_inv (d : Hom₂ X p q) {g : BasePath X.graph u w} :
    disc g d.inv = (disc (g.trans q.symm) d)⁻¹ := by
  have h : d.inv ⊙ d = law (BaseEq.tr (.symm_trans p) (.sym (.symm_trans q))) := by
    have := congrArg (· ⬝ law (.sym (.symm_trans q))) (nat_symm_trans d)
    simpa using this
  rw [eq_inv_iff_mul_eq_one, ← disc_hcomp, h, disc_law]

/-- The disc at the start of `refl` of a derivation from a loop to `refl` is its own disc. -/
theorem disc_refl {p : BasePath X.graph v v} (d : Hom₂ X p (.refl v)) :
    disc (.refl v) d = .mk d :=
  mk_eq_iff.2 ((Sim.trans_law _ _).tr ((Sim.hcomp_one' (by base_law) _).tr (.one_hcomp d)))

/-- Up to commutators, a disc does not depend on the way that leads to it. -/
theorem of_disc_congr {g g' : BasePath X.graph u v} (h : Hom₂ X g g') (d : Hom₂ X p q) :
    Group.Abelianization.of (disc g d) = Group.Abelianization.of (disc g' d) := by
  have e := (disc_hcomp (.refl u) h d).symm.trans (disc_hcomp' (.refl u) h d)
  rw [disc_congr (.refl_trans g), disc_congr (.refl_trans g')] at e
  have := congrArg Group.Abelianization.of e
  rw [map_mul, map_mul, mul_comm] at this
  exact (mul_right_cancel this).symm

/-- A derivation from `p` to `p` whose disc is trivial is trivial. -/
theorem eq_one_of_disc {d : Hom₂ X p p} (h : disc g d = 1) : d = one p := by
  have h := mk_eq_iff.1 (h.trans one_def)
  have h : Sim ((one g ⊙ d) ⊙ one (g.trans p).symm) (Hom₂.one (.refl u)) :=
    (Sim.trans_law _ _).sym.tr h
  have a : Sim (one g.symm ⊙ (((one g ⊙ d) ⊙ one (g.trans p).symm) ⊙ one (g.trans p))) d := by
    refine (Sim.hcomp (.rfl _) (Sim.assoc _ _ _)).tr ?_
    rw [law_hcomp_law]
    refine (Sim.hcomp (.rfl _) (.hcomp_one' (.symm_trans _) _)).tr ?_
    refine (Sim.assoc _ _ _).sym.tr ?_
    rw [law_hcomp_law]
    exact .one_hcomp' (.symm_trans _) d
  refine (a.sym.tr ((Sim.hcomp (.rfl _) (.hcomp h (.rfl _))).tr ?_)).eq
  rw [law_hcomp_law, law_hcomp_law]
  exact .law _ _ (by base_law)

end TwoComplex

end ComputationalPaths
