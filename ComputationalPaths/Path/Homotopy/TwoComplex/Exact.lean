/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Counts
import ComputationalPaths.Path.Homotopy.TwoComplex.Disc

/-!
# Counts decide derivations

Let `p` and `q` be base paths from `v` to `w` in a 2-complex.

* `derivEq_iff_uses`: two derivations of `p = q` are equal exactly when they use each cell
  equally often at each place.
* `exists_uses_iff`: a count of cells is the count of a derivation of `p = q` exactly when its
  boundary is `edges p - edges q`.
* `hom₂Equiv`: so derivations of `p = q`, up to equality, are the solutions of one linear
  equation.
* `piTwoEquiv`: for `p = q = refl v`, the second homotopy group is the kernel of the boundary.

There is no condition on the complex.  It need not be connected, finite or given by a
rewriting system.

The theorem is classical: the kernel of `boundary` is the second homology group of the
universal cover, and the comparison goes back to Reidemeister and Whitehead.  The proof here
is algebraic.  Discs up to commutators are counts of cells (`discSum_uses`), and a disc with
trivial loop is not lost when commutators are divided out (`Disc.eq_one_of_commutator`).  For
the second statement, a loop that crosses every edge zero times at every place is a product
of commutators of loops of discs (`loopSum_edges`).  This is the fact behind the Magnus
embedding.
-/

namespace ComputationalPaths

open TypedPath

universe u

namespace TwoComplex

variable {X : TwoComplex.{u}} {u v w : X.graph.Vertex}

/-- A base path for an arrow of the presented groupoid. -/
noncomputable def rep (f : X.Arrow v w) : BasePath X.graph v w := Quotient.out f

@[simp] theorem arr_rep (f : X.Arrow v w) : arr (rep f) = f := Quotient.out_eq f

theorem nonempty_hom₂_iff {p q : BasePath X.graph v w} :
    Nonempty (Hom₂ X p q) ↔ (arr p : X.Arrow v w) = arr q := by
  rw [arr_eq_iff, ← nonempty_deriv_iff]
  exact ⟨fun ⟨d⟩ => Quotient.inductionOn d fun d => ⟨d⟩, fun ⟨d⟩ => ⟨.mk d⟩⟩

/-! ## Counts of discs -/

namespace Hom₂

/-- How often a derivation, up to equality, uses each cell at each place. -/
noncomputable def uses {p q : BasePath X.graph v w} : Hom₂ X p q → X.Chain X.Cell v :=
  Quotient.lift TwoComplex.uses fun _ _ h => DerivEq.uses_eq h

@[simp] theorem uses_mk {p q : BasePath X.graph v w} (d : Deriv X p q) :
    (mk d).uses = TwoComplex.uses d := rfl

@[simp] theorem uses_law {p q : BasePath X.graph v w} (h : BaseEq p q) :
    (law h : Hom₂ X p q).uses = 0 := rfl

@[simp] theorem uses_trans {p q r : BasePath X.graph v w} (d : Hom₂ X p q) (e : Hom₂ X q r) :
    (d ⬝ e).uses = d.uses + e.uses := by
  induction d using ind; induction e using ind; rfl

@[simp] theorem uses_symm {p q : BasePath X.graph v w} (d : Hom₂ X p q) :
    d.symm.uses = - d.uses := by
  induction d using ind; rfl

@[simp] theorem uses_hcomp {x : X.graph.Vertex} {p p' : BasePath X.graph v w}
    {q q' : BasePath X.graph w x} (d : Hom₂ X p p') (e : Hom₂ X q q') :
    (d ⊙ e).uses = d.uses + shift (arr p) e.uses := by
  induction d using ind; induction e using ind; rfl

theorem boundary_uses {p q : BasePath X.graph v w} (d : Hom₂ X p q) :
    boundary d.uses = edges p - edges q := by
  induction d using ind; exact TwoComplex.boundary_uses _

end Hom₂

open Hom₂

/-- How often a disc uses each cell at each place. -/
noncomputable def Disc.uses : Disc X v →* Multiplicative (X.Chain X.Cell v) :=
  MonoidHom.mk' (Quotient.lift (fun a => .ofAdd a.2.uses) fun _ _ ⟨_, _, h⟩ => by
    simpa using congrArg Hom₂.uses h) fun a b => by
    induction a using Disc.ind with | _ p d =>
    induction b using Disc.ind with | _ q e =>
    have h : (arr p : X.Arrow v v) = arr (.refl v) := nonempty_hom₂_iff.1 ⟨d⟩
    change Multiplicative.ofAdd ((d ⊙ e) ⬝ law _).uses = _
    rw [uses_trans, uses_hcomp, h, shift_refl, uses_law, add_zero]
    rfl

@[simp] theorem Disc.uses_mk {p : BasePath X.graph v v} (d : Hom₂ X p (.refl v)) :
    Disc.uses (Disc.mk d) = .ofAdd d.uses := rfl

@[simp] theorem uses_disc (g : BasePath X.graph u v) {p q : BasePath X.graph v w}
    (d : Hom₂ X p q) : Disc.uses (disc g d) = .ofAdd (shift (arr g) d.uses) := by
  simp [disc]

/-- Every count of cells is the count of a disc. -/
theorem Disc.uses_surjective : Function.Surjective (Disc.uses (X := X) (v := v)) := by
  intro c
  induction c using Multiplicative.rec with | _ c =>
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨1, map_one _⟩
  | add c c' ih ih' =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := ih'
      exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩
  | single s n =>
      refine ⟨disc (rep s.arrow) (.mk (.cell s.item)) ^ n, ?_⟩
      have h : s.arrow.trans (arr (.refl _)) = s.arrow := by
        obtain ⟨a, b, c, f⟩ := s
        induction f using Quotient.ind
        exact arr_law (.trans_refl _)
      have e : shift (arr (rep s.arrow)) (Hom₂.mk (.cell s.item)).uses = Finsupp.single s 1 := by
        simp [TwoComplex.uses, At.move, h]
      rw [map_zpow, uses_disc, e]
      refine (ofAdd_zsmul _ _).symm.trans (congrArg Multiplicative.ofAdd ?_)
      rw [← Finsupp.singleAddHom_apply, ← map_zsmul, smul_eq_mul, mul_one,
        Finsupp.singleAddHom_apply]

/-! ## Discs up to commutators are counts -/

/-- The disc, up to commutators, of a count of cells. -/
noncomputable def discSum : X.Chain X.Cell v →+ Additive (Group.Abelianization (Disc X v)) :=
  Finsupp.liftAddHom fun s => (zmultiplesHom _)
    (Additive.ofMul (Group.Abelianization.of (disc (rep s.arrow) (.mk (.cell s.item)))))

/-- **Up to commutators a disc is determined by its count.** -/
theorem discSum_uses (g : BasePath X.graph u v) {p q : BasePath X.graph v w} (d : Deriv X p q) :
    discSum (shift (arr g) (uses d)) = Additive.ofMul (Group.Abelianization.of (disc g (.mk d))) := by
  induction d generalizing u with
  | law h =>
      have := disc_law (X := X) g h
      rw [Hom₂.law] at this
      simp [uses, this]
  | cell c =>
      simp only [uses, shift_single, discSum, Finsupp.liftAddHom_apply_single,
        zmultiplesHom_apply, one_zsmul, At.move]
      have h : (arr (rep ((arr g).trans (arr (.refl _)))) : X.Arrow _ _) = arr g :=
        (arr_rep _).trans (arr_law (.trans_refl g))
      obtain ⟨δ⟩ := nonempty_hom₂_iff.2 h
      exact congrArg Additive.ofMul (of_disc_congr δ _)
  | symm d ih =>
      have := disc_symm g (.mk d)
      rw [Hom₂.symm] at this
      simp only [uses, map_neg, ih]
      exact (congrArg (fun a => Additive.ofMul (Group.Abelianization.of a)) this).symm
  | trans d e ih ih' =>
      simp only [uses, map_add, ih, ih']
      exact (congrArg (fun a => Additive.ofMul (Group.Abelianization.of a))
        (disc_trans g (.mk d) (.mk e))).symm
  | hcomp d e ih ih' =>
      simp only [uses, map_add, ih, shift_arr_trans, ih']
      rw [add_comm]
      exact (congrArg (fun a => Additive.ofMul (Group.Abelianization.of a))
        (disc_hcomp' g (.mk d) (.mk e))).symm
  | inv d ih =>
      simp only [uses, map_neg, shift_arr_trans, ih]
      obtain ⟨δ⟩ := nonempty_hom₂_iff.2
        ((Deriv.law (.rfl g)).hcomp d.inv).arr_eq
      rw [of_disc_congr δ]
      exact (congrArg (fun a => Additive.ofMul (Group.Abelianization.of a)) (disc_inv (.mk d))).symm

/-- Derivations with the same count are equal. -/
theorem Hom₂.uses_injective {p q : BasePath X.graph v w} :
    Function.Injective (Hom₂.uses : Hom₂ X p q → _) := by
  intro d e h
  induction d using ind with | _ d =>
  induction e using ind with | _ e =>
  have key : disc (.refl v) (.mk (d.trans e.symm)) = 1 := by
    refine Disc.eq_one_of_commutator ?_ (by rw [rim_disc]; group)
    have a := discSum_uses (.refl v) (d.trans e.symm)
    have b : TwoComplex.uses (d.trans e.symm) = 0 := by
      change TwoComplex.uses d + - TwoComplex.uses e = 0
      rw [show TwoComplex.uses d = TwoComplex.uses e from h, add_neg_cancel]
    rw [b, map_zero, map_zero] at a
    rw [← Group.Abelianization.ker_of]
    exact (congrArg Additive.toMul a).symm
  have := congrArg (· ⬝ mk e) (eq_one_of_disc _ key)
  change (mk d ⬝ (mk e).symm) ⬝ mk e = _ at this
  simpa using this

/-- **Counts decide derivations.**  Two derivations of the same equality are equal exactly when
they use each cell equally often at each place. -/
theorem derivEq_iff_uses {p q : BasePath X.graph v w} {d e : Deriv X p q} :
    DerivEq d e ↔ uses d = uses e :=
  ⟨DerivEq.uses_eq, fun h => mk_eq_iff.1 (Hom₂.uses_injective h)⟩

/-- An example: `DerivEq` has no rule for a composite under an inverse, but the rule follows,
because both sides have the same count. -/
theorem derivEq_inv_trans {p q r : BasePath X.graph v w} (d : Deriv X p q) (e : Deriv X q r) :
    DerivEq (d.trans e).inv (d.inv.trans e.inv) :=
  derivEq_iff_uses.2 (by simp only [uses, map_add, d.inv.arr_eq, neg_add])

/-! ## Loops without edges -/

/-- The loops of discs at `v`, in the free group on all edges. -/
noncomputable abbrev Rims (X : TwoComplex.{u}) (v : X.graph.Vertex) :
    Subgroup (FreeGroup X.graph.Edges) :=
  (Disc.rim (X := X) (v := v)).range

/-- Go along `p` and back along `q`, for two paths that give the same arrow. -/
noncomputable def between (p q : BasePath X.graph v w) (h : (arr p : X.Arrow v w) = arr q) :
    Rims X v :=
  ⟨p.word * q.word⁻¹, by
    obtain ⟨d⟩ := nonempty_hom₂_iff.2 h
    exact ⟨disc (.refl v) d, by rw [rim_disc]; simp [BasePath.word]⟩⟩

theorem arr_rep_trans (f : X.Arrow u v) (p : BasePath X.graph v w) :
    (arr ((rep f).trans p) : X.Arrow u w) = arr (rep (f.trans (arr p))) := by
  rw [arr_rep]; exact congrArg (fun f' : X.Arrow u v => f'.trans (arr p)) (arr_rep f)

/-- The loop, up to commutators, that a count of edges gives.  An edge at a place gives the
loop that goes to the place, along the edge, and back. -/
noncomputable def loopSum : X.Chain X.graph.Edge v →+ Additive (Group.Abelianization (Rims X v)) :=
  Finsupp.liftAddHom fun s => (zmultiplesHom _)
    (Additive.ofMul (Group.Abelianization.of (between _ _ (arr_rep_trans s.arrow (.edge s.item)))))

/-- The loop, up to commutators, that the count of a base path gives. -/
theorem loopSum_edges (g : BasePath X.graph u v) (p : BasePath X.graph v w) :
    loopSum (shift (arr g) (edges p)) =
      Additive.ofMul (Group.Abelianization.of (between _ _ (arr_rep_trans (arr g : X.Arrow u v) p))) := by
  induction p generalizing u with
  | edge e =>
      simp only [edges, shift_single, loopSum, Finsupp.liftAddHom_apply_single,
        zmultiplesHom_apply, one_zsmul, At.move]
      have h : (arr g).trans (arr (.refl _)) = (arr g : X.Arrow _ _) := arr_law (.trans_refl g)
      exact congrArg (fun f : X.Arrow _ _ => Additive.ofMul (Group.Abelianization.of
        (between _ _ (arr_rep_trans f (.edge e))))) h
  | refl v =>
      have h : (arr g).trans (arr (.refl _)) = (arr g : X.Arrow _ _) := arr_law (.trans_refl g)
      have : between _ _ (arr_rep_trans (arr g : X.Arrow u v) (.refl v)) = 1 :=
        Subtype.ext (by simp [between, BasePath.word, h])
      simp [edges, this]
  | symm p ih =>
      simp only [edges, map_neg, shift_arr_trans, ih]
      rw [← ofMul_inv, ← map_inv]
      refine congrArg (fun a => Additive.ofMul (Group.Abelianization.of a)) (Subtype.ext ?_)
      have h : (arr (g.trans p.symm)).trans (arr p) = (arr g : X.Arrow _ _) :=
        arr_law (.tr (.assoc _ _ _) (.tr (.trans_congr (.rfl _) (.symm_trans _)) (.trans_refl _)))
      simp only [between, BasePath.word, Subgroup.coe_inv, h]
      change _ = _ * (rep (arr (g.trans p.symm))).word⁻¹
      group
  | trans p q ih ih' =>
      simp only [edges, map_add, shift_arr_trans, ih, ih']
      rw [← ofMul_mul, ← map_mul]
      refine congrArg (fun a => Additive.ofMul (Group.Abelianization.of a)) (Subtype.ext ?_)
      have h : (arr (g.trans p)).trans (arr q) = ((arr g).trans (arr (p.trans q)) : X.Arrow _ _) :=
        arr_law (.assoc _ _ _)
      simp only [between, BasePath.word, Subgroup.coe_mul, h]
      change _ * _ * (rep (arr (g.trans p))).word⁻¹ * _ = _
      group

/-- A loop of a disc that crosses every edge zero times at every place is also the loop of a
product of commutators of discs. -/
theorem exists_commutator_of_edges {p : BasePath X.graph v v}
    (h : (arr p : X.Arrow v v) = arr (.refl v)) (h₀ : edges (X := X) p = 0) :
    ∃ a ∈ commutator (Disc X v), Disc.rim a = p.word := by
  have e := loopSum_edges (X := X) (.refl v) p
  rw [h₀, map_zero, map_zero] at e
  let r : Rims X v := between (rep (arr (.refl v))) (.refl v) (arr_rep _)
  have k : (arr (.refl v)).trans (arr p) = (arr (.refl v) : X.Arrow v v) :=
    (arr_law (.refl_trans p)).trans h
  have e' : between _ _ (arr_rep_trans (arr (.refl v) : X.Arrow v v) p) =
      r * between p (.refl v) h * r⁻¹ := Subtype.ext (by
    simp only [r, between, k, BasePath.word, Subgroup.coe_mul, Subgroup.coe_inv]
    group)
  rw [e'] at e
  have c : between p (.refl v) h ∈ commutator (Rims X v) := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
    have := congrArg Additive.toMul e
    simpa [mul_comm] using this.symm
  have m : commutator (Rims X v) =
      (commutator (Disc X v)).map (Disc.rim (X := X) (v := v)).rangeRestrict := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 (MonoidHom.rangeRestrict_surjective _)]
  rw [m] at c
  obtain ⟨a, ha, e⟩ := c
  exact ⟨a, ha, by simpa [between, BasePath.word] using congrArg Subtype.val e⟩

/-! ## Which counts occur -/

/-- A count of cells without boundary is the count of a derivation of `refl v = refl v`. -/
theorem exists_uses_of_boundary {c : X.Chain X.Cell v} (h : boundary c = 0) :
    ∃ d : Hom₂ X (.refl v) (.refl v), d.uses = c := by
  obtain ⟨a, ha⟩ := Disc.uses_surjective (Multiplicative.ofAdd c)
  induction a using Disc.ind with | _ p d =>
  have hd : d.uses = c := ha
  have h₀ : edges (X := X) p = 0 := by
    have := d.boundary_uses
    rw [hd, h] at this
    simpa [edges] using this.symm
  obtain ⟨b, hb, e⟩ := exists_commutator_of_edges (nonempty_hom₂_iff.1 ⟨d⟩) h₀
  obtain ⟨d', hd'⟩ := Disc.exists_of_rim_eq_one (a := .mk d * b⁻¹) (by
    rw [map_mul, map_inv, e, Disc.rim_mk, mul_inv_cancel])
  refine ⟨d', ?_⟩
  have k : Disc.uses b = 1 := Group.Abelianization.commutator_le_ker Disc.uses hb
  have := congrArg Disc.uses hd'
  rw [map_mul, map_inv, k, inv_one, mul_one, ha] at this
  exact (congrArg Multiplicative.toAdd this).symm

/-- **Which counts occur.**  A count of cells is the count of a derivation of `p = q` exactly
when its boundary is `edges p - edges q`. -/
theorem exists_uses_iff {p q : BasePath X.graph v w} {c : X.Chain X.Cell v} :
    (∃ d : Deriv X p q, uses d = c) ↔ boundary c = edges p - edges q := by
  constructor
  · rintro ⟨d, rfl⟩; exact boundary_uses d
  · intro h
    obtain ⟨d⟩ := nonempty_hom₂_iff.2 (arr_eq_of_boundary h)
    obtain ⟨e, he⟩ := exists_uses_of_boundary (c := c - d.uses) (by
      rw [map_sub, h, d.boundary_uses, sub_self])
    obtain ⟨f, hf⟩ : ∃ f : Hom₂ X p q, f.uses = c :=
      ⟨law (.sym (.refl_trans p)) ⬝ (e ⊙ one p) ⬝ law (.refl_trans p) ⬝ d, by simp [he]⟩
    induction f using ind with | _ f =>
    exact ⟨f, hf⟩

/-- Two base paths are equal in the presented groupoid exactly when the difference of their
counts of edges is a boundary. -/
theorem baseEqR_iff_boundary {p q : BasePath X.graph v w} :
    BaseEqR X.rel p q ↔ ∃ c : X.Chain X.Cell v, boundary c = edges p - edges q := by
  rw [← nonempty_deriv_iff]
  exact ⟨fun ⟨d⟩ => ⟨_, boundary_uses d⟩, fun ⟨_, h⟩ => ⟨(exists_uses_iff.2 h).choose⟩⟩

/-- **Derivations are the solutions of a linear equation.**  Up to equality, the derivations of
`p = q` are the counts of cells with boundary `edges p - edges q`. -/
noncomputable def hom₂Equiv (p q : BasePath X.graph v w) :
    Hom₂ X p q ≃ { c : X.Chain X.Cell v // boundary c = edges p - edges q } :=
  Equiv.ofBijective (fun d => ⟨d.uses, d.boundary_uses⟩)
    ⟨fun _ _ h => Hom₂.uses_injective (congrArg Subtype.val h), fun ⟨_, h⟩ =>
      let ⟨d, hd⟩ := exists_uses_iff.2 h
      ⟨.mk d, Subtype.ext hd⟩⟩

/-- Equal derivations, as a library `Path` between their counts.  It fails for derivations with
different counts. -/
noncomputable def usesPath {p q : BasePath X.graph v w} {d e : Deriv X p q} (h : DerivEq d e) :
    Path (uses d) (uses e) := Path.stepChain h.uses_eq

/-! ## The second homotopy group -/

/-- The second homotopy group of the complex at `v`: derivations of `refl v = refl v`. -/
def PiTwo (X : TwoComplex.{u}) (v : X.graph.Vertex) : Type u := Hom₂ X (.refl v) (.refl v)

namespace PiTwo

/-- How often an element uses each cell at each place. -/
noncomputable def uses (d : PiTwo X v) : X.Chain X.Cell v := Hom₂.uses d

theorem uses_injective : Function.Injective (uses : PiTwo X v → _) := Hom₂.uses_injective

instance : Zero (PiTwo X v) := ⟨one _⟩

instance : Add (PiTwo X v) := ⟨Hom₂.trans⟩

instance : Neg (PiTwo X v) := ⟨Hom₂.symm⟩

/-- The group structure is composition.  It is commutative. -/
instance : AddCommGroup (PiTwo X v) where
  add_assoc := Hom₂.assoc
  zero_add := one_trans _
  add_zero := trans_one _
  neg_add_cancel := symm_trans
  add_comm d e := uses_injective <|
    (uses_trans _ _).trans ((add_comm _ _).trans (uses_trans _ _).symm)
  nsmul := nsmulRec
  zsmul := zsmulRec

end PiTwo

/-- An element of the second homotopy group as a count without boundary. -/
noncomputable def PiTwo.toKer : PiTwo X v →+ (boundary (X := X) (v := v)).ker where
  toFun d := ⟨d.uses, (Hom₂.boundary_uses d).trans (sub_self _)⟩
  map_zero' := rfl
  map_add' d e := Subtype.ext (uses_trans d e)

/-- **The second homotopy group is the kernel of the boundary.** -/
noncomputable def piTwoEquiv (X : TwoComplex.{u}) (v : X.graph.Vertex) :
    PiTwo X v ≃+ (boundary (X := X) (v := v)).ker :=
  AddEquiv.ofBijective PiTwo.toKer
    ⟨fun _ _ h => PiTwo.uses_injective (congrArg Subtype.val h), fun ⟨_, h⟩ =>
      let ⟨d, hd⟩ := exists_uses_of_boundary h
      ⟨d, Subtype.ext hd⟩⟩

/-- A count of cells without boundary is the count of an element of the second homotopy group. -/
theorem PiTwo.exists_uses {c : X.Chain X.Cell v} (h : boundary c = 0) :
    ∃ d : PiTwo X v, d.uses = c := exists_uses_of_boundary h

theorem piTwoEquiv_apply (d : PiTwo X v) : (piTwoEquiv X v d : X.Chain X.Cell v) = d.uses := rfl

end TwoComplex

end ComputationalPaths
