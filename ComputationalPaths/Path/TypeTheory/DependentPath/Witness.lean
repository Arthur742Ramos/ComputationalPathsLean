/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Leaves

/-!
# Witnesses

A *witness* of a closed point `a` of the base is a vertex `v` with a path from `a`
to `v`.  Two witnesses count as the same if a base path accounts for the difference.
So a point has a set of witnesses, `IsCls R a c`, and a path from `a` to `b` carries
such sets for `a` to such sets for `b`.

* `W`: a set of witnesses for each component of base type.  The other components
  carry no data.
* `Good R sh a w`: `w` has the shape `sh` and holds witnesses of the components of `a`.
* `mv a b k w`: move `w` from `a` to `b` along paths `k` between the components.
* `tr`, `fwd`, `bwd`, `trI`: moving along the paths that a term gives, and along a
  path itself, in both directions.  `mv_square` is naturality.
-/

-- Lean 4.37's sparse matcher depends on choice through core bitwise arithmetic.
-- Use ordinary constructor splitting to retain constructive axiom dependencies.
set_option backward.match.sparseCases false

namespace ComputationalPaths.DependentPath.ClosedTerms

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Witnesses of a point of the base -/

/-- Sets of vertices with a path to them. -/
abbrev Cls (S : Families.{u} G) := G.Vertex → Tm S → Prop

/-- `c` is a full set of witnesses of `a`: it is not empty, and two of its elements
differ by a base path. -/
structure IsCls (R : Relations G) (a : Tm S) (c : Cls S) : Prop where
  path : ∀ {v p}, c v p → IsPath R a (.vertex v) p
  some : ∃ v p, c v p
  iff : ∀ {v p}, c v p → ∀ {v' p'}, c v' p' ↔ ∃ r : BasePath G v v',
    Same R a (.vertex v') p' (Tm.tr a (.vertex v) (.vertex v') p (quote S r))

/-- Move witnesses of `a` to witnesses of `b` along a path `k` from `a` to `b`. -/
def act (R : Relations G) (a b k : Tm S) (c : Cls S) : Cls S := fun v p =>
  IsPath R b (.vertex v) p ∧ c v (Tm.tr a b (.vertex v) k p)

/-- The witnesses of a vertex: the base paths from it. -/
def vertexCls (R : Relations G) (v : G.Vertex) : Cls S := fun w p =>
  ∃ r : BasePath G v w, Same R (.vertex v) (.vertex w) p (quote S r)

namespace IsCls

variable {a b d k k' p p' : Tm S} {c : Cls S} {v : G.Vertex}

theorem resp (hc : IsCls R a c) (h : c v p) (e : Same R a (.vertex v) p' p) : c v p' :=
  (hc.iff h).2 ⟨.refl v, e.trans (Same.tr_refl (hc.path h)).sym⟩

theorem resp_iff (hc : IsCls R a c) (e : Same R a (.vertex v) p' p) : c v p' ↔ c v p :=
  ⟨fun h => hc.resp h e.sym, fun h => hc.resp h e⟩

theorem vertex (v : G.Vertex) : IsCls (S := S) R (.vertex v) (vertexCls R v) where
  path := fun ⟨_, h⟩ => h.isPath.1
  some := ⟨v, _, .refl v, .rfl (.quote _)⟩
  iff := by
    rintro w p ⟨r, h⟩ w' p'
    constructor
    · rintro ⟨r', h'⟩
      exact ⟨.trans (.symm r) r', h'.trans ((Same.tr_sy_cancel (.quote r) (.quote r')).sym.trans
        (Same.tr_left h.sym ((IsPath.quote r).sy.tr (.quote r'))))⟩
    · rintro ⟨r', h'⟩
      exact ⟨.trans r r', h'.trans (Same.tr_left h (.quote _))⟩

theorem act (hc : IsCls R a c) (hk : IsPath R a b k) : IsCls R b (act R a b k c) where
  path h := h.1
  some := by
    obtain ⟨v, p, h⟩ := hc.some
    have hp := hc.path h
    exact ⟨v, Tm.tr b a (.vertex v) (Tm.sy a b k) p, hk.sy.tr hp,
      hc.resp h (Same.tr_sy_cancel hk hp)⟩
  iff := by
    rintro v p ⟨hp, h⟩ v' p'
    constructor
    · rintro ⟨hp', h'⟩
      obtain ⟨r, e⟩ := (hc.iff h).1 h'
      exact ⟨r, .cancel_left hk hp' (hp.tr (.quote r)) (e.trans (Same.assoc hk hp (.quote r)))⟩
    · rintro ⟨r, e⟩
      exact ⟨e.isPath.1, (hc.iff h).2 ⟨r, (Same.tr_right hk e).trans
        (Same.assoc hk hp (.quote r)).sym⟩⟩

theorem act_congr (hc : IsCls R a c) (e : Same R a b k k') :
    ClosedTerms.act R a b k c = ClosedTerms.act R a b k' c := by
  funext v p
  exact propext (and_congr_right fun hp => hc.resp_iff (Same.tr_left e hp))

theorem act_refl (hc : IsCls R a c) (e : Same R a a k (.refl a)) :
    ClosedTerms.act R a a k c = c := by
  funext v p
  refine propext ⟨fun ⟨hp, h⟩ => ?_, fun h => ?_⟩
  · exact hc.resp h ((Same.tr_left e hp).trans (Same.refl_tr hp)).sym
  · have hp := hc.path h
    exact ⟨hp, hc.resp h ((Same.tr_left e hp).trans (Same.refl_tr hp))⟩

theorem act_act (hc : IsCls R a c) (hk : IsPath R a b k) (hk' : IsPath R b d k') :
    ClosedTerms.act R b d k' (ClosedTerms.act R a b k c) =
      ClosedTerms.act R a d (Tm.tr a b d k k') c := by
  funext v p
  refine propext (and_congr_right fun hp => ?_)
  exact (and_iff_right (hk'.tr hp)).trans (hc.resp_iff (Same.assoc hk hk' hp)).symm

/-- A base path moves the witnesses of its start to those of its end. -/
theorem act_quote {w : G.Vertex} {r : BasePath G v w}
    (e : Same (S := S) R (.vertex v) (.vertex w) k (quote S r)) :
    ClosedTerms.act R (.vertex v) (.vertex w) k (vertexCls R v) = vertexCls R w := by
  have hk := e.isPath.1
  funext x p
  refine propext ⟨fun ⟨hp, r', h⟩ => ⟨.trans (.symm r) r', ?_⟩, fun ⟨r', h⟩ =>
    ⟨h.isPath.1, .trans r r', Same.tr e h⟩⟩
  exact .cancel_left hk hp (.quote _) (h.trans ((Same.tr_sy_cancel (.quote r) (.quote r')).sym.trans
    (Same.tr_left e.sym ((IsPath.quote r).sy.tr (.quote r')))))

/-- **A path that moves the witnesses of `v` to those of `w` is a base path.** -/
theorem quote_of_act {w : G.Vertex} (hk : IsPath R (.vertex v) (.vertex w) k)
    (h : ClosedTerms.act R (.vertex v) (.vertex w) k (vertexCls R v) = vertexCls R w) :
    ∃ r : BasePath G v w, Same R (.vertex v) (.vertex w) k (quote S r) := by
  have : vertexCls (S := S) R w w (.refl (.vertex w)) := ⟨.refl w, .rfl (.quote (.refl w))⟩
  rw [← h] at this
  obtain ⟨_, r, e⟩ := this
  exact ⟨r, (Same.tr_refl hk).sym.trans e⟩

end IsCls

/-! ## Witnesses of a term -/

/-- A set of witnesses for each component of base type. -/
inductive W (S : Families.{u} G) where
  /-- Witnesses of a point of the base. -/
  | cls (c : Cls S)
  /-- Witnesses of a pair. -/
  | pair (x y : W S)
  /-- No data. -/
  | star

/-- The first component. -/
def W.fst : W S → W S
  | pair x _ => x
  | _ => star

/-- The second component. -/
def W.snd : W S → W S
  | pair _ y => y
  | _ => star

/-- `w` consists of witnesses of the components of `a`. -/
def Good (R : Relations G) : Shape → Tm S → W S → Prop
  | .leaf, a, w => ∃ c, w = .cls c ∧ IsCls R a c
  | .node l r, a, w => ∃ x y, w = .pair x y ∧ Good R l (.fst a) x ∧ Good R r (.snd a) y
  | .none, _, w => w = .star

/-- Move witnesses from `a` to `b`, along the path `k π` in the component `π`. -/
def mv (R : Relations G) : Tm S → Tm S → (List Bool → Tm S) → W S → W S
  | a, b, k, .cls c => .cls (act R a b (k []) c)
  | a, b, k, .pair x y => .pair (mv R (.fst a) (.fst b) (fun π => k (false :: π)) x)
      (mv R (.snd a) (.snd b) (fun π => k (true :: π)) y)
  | _, _, _, .star => .star

/-- `k` gives a path from `a` to `b` in each component of base type. -/
def IsFam (R : Relations G) (Γ : Ctx S) (sh : Shape) (a b : Tm S) (k : List Bool → Tm S) : Prop :=
  ∀ π, sh.At π → Derivable R (tm Γ (k π) (.id .base (app π a) (app π b)))

section Mv

variable {sh : Shape} {a b d : Tm S} {k k' : List Bool → Tm S} {w : W S}

theorem Good.mv (h : Good R sh a w) (hk : IsFam R [] sh a b k) : Good R sh b (mv R a b k w) := by
  induction sh generalizing a b k w with
  | leaf => obtain ⟨c, rfl, hc⟩ := h; exact ⟨_, rfl, hc.act (hk [] trivial)⟩
  | node l r il ir =>
      obtain ⟨x, y, rfl, hx, hy⟩ := h
      exact ⟨_, _, rfl, il hx fun π h => hk (false :: π) h, ir hy fun π h => hk (true :: π) h⟩
  | none => cases h; exact rfl

theorem Good.mv_congr (h : Good R sh a w)
    (e : ∀ π, sh.At π → Same R (app π a) (app π b) (k π) (k' π)) :
    ClosedTerms.mv R a b k w = ClosedTerms.mv R a b k' w := by
  induction sh generalizing a b k k' w with
  | leaf => obtain ⟨c, rfl, hc⟩ := h; exact congrArg W.cls (hc.act_congr (e [] trivial))
  | node l r il ir =>
      obtain ⟨x, y, rfl, hx, hy⟩ := h
      exact congr2 W.pair (il hx fun π h => e (false :: π) h)
        (ir hy fun π h => e (true :: π) h)
  | none => cases h; exact rfl

theorem Good.mv_refl (h : Good R sh a w)
    (e : ∀ π, sh.At π → Same R (app π a) (app π a) (k π) (.refl (app π a))) :
    ClosedTerms.mv R a a k w = w := by
  induction sh generalizing a k w with
  | leaf => obtain ⟨c, rfl, hc⟩ := h; exact congrArg W.cls (hc.act_refl (e [] trivial))
  | node l r il ir =>
      obtain ⟨x, y, rfl, hx, hy⟩ := h
      exact congr2 W.pair (il hx fun π h => e (false :: π) h)
        (ir hy fun π h => e (true :: π) h)
  | none => cases h; exact rfl

theorem Good.mv_mv (h : Good R sh a w) (hk : IsFam R [] sh a b k) (hk' : IsFam R [] sh b d k') :
    ClosedTerms.mv R b d k' (ClosedTerms.mv R a b k w) = ClosedTerms.mv R a d
      (fun π => Tm.tr (app π a) (app π b) (app π d) (k π) (k' π)) w := by
  induction sh generalizing a b d k k' w with
  | leaf =>
      obtain ⟨c, rfl, hc⟩ := h
      exact congrArg W.cls (hc.act_act (hk [] trivial) (hk' [] trivial))
  | node l r il ir =>
      obtain ⟨x, y, rfl, hx, hy⟩ := h
      exact congr2 W.pair (il hx (fun π h => hk (false :: π) h) fun π h => hk' (false :: π) h)
        (ir hy (fun π h => hk (true :: π) h) fun π h => hk' (true :: π) h)
  | none => cases h; exact rfl

/-- The paths `k`, backwards. -/
def inv (a b : Tm S) (k : List Bool → Tm S) (π : List Bool) : Tm S :=
  Tm.sy (app π a) (app π b) (k π)

theorem IsFam.inv {Γ : Ctx S} (hk : IsFam R Γ sh a b k) : IsFam R Γ sh b a (inv a b k) :=
  fun π h =>
    let p := hk π h
    let ⟨hB, h₁, h₂⟩ := p.regular.2.id_inv
    .symm p.regular.1 hB h₁ h₂ p

theorem IsFam.tr (hk : IsFam R [] sh a b k) (hk' : IsFam R [] sh b d k') : IsFam R [] sh a d
    (fun π => Tm.tr (app π a) (app π b) (app π d) (k π) (k' π)) :=
  fun π h => IsPath.tr (hk π h) (hk' π h)

theorem Good.mv_inv (h : Good R sh a w) (hk : IsFam R [] sh a b k) :
    ClosedTerms.mv R b a (ClosedTerms.inv a b k) (ClosedTerms.mv R a b k w) = w := by
  rw [h.mv_mv hk hk.inv]
  exact h.mv_refl fun π hπ =>
    let p := hk π hπ
    .trans_symm .nil (.base .nil) (IsPath.left p) (IsPath.right p) p

theorem Good.inv_mv (h : Good R sh b w) (hk : IsFam R [] sh a b k) :
    ClosedTerms.mv R a b k (ClosedTerms.mv R b a (ClosedTerms.inv a b k) w) = w := by
  rw [h.mv_mv hk.inv hk]
  exact h.mv_refl fun π hπ => .sy_tr (hk π hπ)

end Mv

/-! ## Moving along the paths that a term gives -/

/-- Apply the components of `u` to the path `p` from `a` to `b`. -/
def ap (u a b p : Tm S) (π : List Bool) : Tm S := Tm.map .base (app π u) a b p

/-- Move witnesses of `u[a, refl a]` to witnesses of `u[b, p]`. -/
def tr (R : Relations G) (u a b p : Tm S) : W S → W S :=
  mv R (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p)) (ap u a b p)

/-- The inverse of `tr`. -/
def trI (R : Relations G) (u a b p : Tm S) : W S → W S :=
  mv R (u.subst (inst₂ b p)) (u.subst (inst₂ a (.refl a)))
    (inv (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p)) (ap u a b p))

/-- Move witnesses along a path from `a` to `b`. -/
def fwd (R : Relations G) (a b p : Tm S) : W S → W S := tr R (.var 1) a b p

/-- Move witnesses along a path from `a` to `b` backwards. -/
def bwd (R : Relations G) (a b p : Tm S) : W S → W S := trI R (.var 1) a b p

theorem ap_subst (u a b p : Tm S) (σ : Nat → Tm S) (π : List Bool) : (ap u a b p π).subst σ =
    ap (u.subst (lift (lift σ))) (a.subst σ) (b.subst σ) (p.subst σ) π := by
  simp only [ap, Tm.map_subst, app_subst]; rfl

theorem inv_subst (a b : Tm S) (k : List Bool → Tm S) (σ : Nat → Tm S) (π : List Bool) :
    (inv a b k π).subst σ = inv (a.subst σ) (b.subst σ) (fun π => (k π).subst σ) π := by
  simp only [inv, Tm.symm_subst, app_subst]; rfl

section Step

variable {Γ : Ctx S} {A T : Ty S} {a b p u x y : Tm S} {k : List Bool → Tm S} {w : W S}

/-- Typed terms give paths in the components of base type. -/
theorem IsFam.ap (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
    (hp : Derivable R (tm Γ p (.id A a b))) (hu : Derivable R (tm (pathCtx Γ A a) u T)) :
    IsFam R Γ (shape T) (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p)) (ap u a b p) := by
  intro π h
  have := Derivable.map ha.regular.1 ha.regular.2 (.base ha.regular.1) ha hb hp (hu.leaf π h)
  rwa [app_subst, app_subst] at this

/-- A closed path, with its type and ends. -/
structure Step (R : Relations G) (A : Ty S) (a b p : Tm S) : Prop where
  /-- The start is typed. -/
  start : Derivable R (tm [] a A)
  /-- The end is typed. -/
  stop : Derivable R (tm [] b A)
  /-- The path is typed. -/
  path : Derivable R (tm [] p (.id A a b))

theorem Step.of_path (hp : Derivable R (tm [] p (.id A a b))) : Step R A a b p :=
  let ⟨_, h, h'⟩ := hp.regular.2.id_inv
  ⟨h, h', hp⟩

theorem Step.refl (ha : Derivable R (tm [] a A)) : Step R A a a (.refl a) :=
  ⟨ha, ha, .refl ha.regular.2 ha⟩

variable (s : Step R A a b p)
include s

theorem Step.sub_start : SubOk R (pathCtx [] A a) [] (inst₂ a (.refl a)) :=
  ((SubOk.id .nil).cons (A := A) (by rw [A.subst_var]; exact s.start)).cons
    (A := .id A.wk a.wk (.var 0))
    (by simpa [Exp.subst, wk_subst_cons, Exp.subst_var] using (Step.refl s.start).path)

theorem Step.sub_stop : SubOk R (pathCtx [] A a) [] (inst₂ b p) :=
  ((SubOk.id .nil).cons (A := A) (by rw [A.subst_var]; exact s.stop)).cons
    (A := .id A.wk a.wk (.var 0))
    (by simpa [Exp.subst, wk_subst_cons, Exp.subst_var] using s.path)

theorem Step.fam (hu : Derivable R (tm (pathCtx [] A a) u T)) :
    IsFam R [] (shape T) (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p)) (ap u a b p) :=
  .ap s.start s.stop s.path hu

theorem Step.endVar : Derivable R (tm (pathCtx [] A a) (.var 1) A.wk.wk) :=
  .endVar .nil s.start.regular.2 s.start

theorem Step.fam_end : IsFam R [] (shape A) a b (ClosedTerms.ap (.var 1) a b p) := by
  have := s.fam s.endVar
  rwa [shape_ren, shape_ren] at this

theorem Good.tr (hu : Derivable R (tm (pathCtx [] A a) u T))
    (h : Good R (shape T) (u.subst (inst₂ a (.refl a))) w) :
    Good R (shape T) (u.subst (inst₂ b p)) (ClosedTerms.tr R u a b p w) := h.mv (s.fam hu)

theorem Good.trI (hu : Derivable R (tm (pathCtx [] A a) u T))
    (h : Good R (shape T) (u.subst (inst₂ b p)) w) :
    Good R (shape T) (u.subst (inst₂ a (.refl a))) (ClosedTerms.trI R u a b p w) :=
  h.mv (s.fam hu).inv

theorem Good.trI_tr (hu : Derivable R (tm (pathCtx [] A a) u T))
    (h : Good R (shape T) (u.subst (inst₂ a (.refl a))) w) :
    ClosedTerms.trI R u a b p (ClosedTerms.tr R u a b p w) = w := h.mv_inv (s.fam hu)

theorem Good.tr_trI (hu : Derivable R (tm (pathCtx [] A a) u T))
    (h : Good R (shape T) (u.subst (inst₂ b p)) w) :
    ClosedTerms.tr R u a b p (ClosedTerms.trI R u a b p w) = w := h.inv_mv (s.fam hu)

theorem Good.fwd (h : Good R (shape A) a w) : Good R (shape A) b (fwd R a b p w) :=
  h.mv s.fam_end

theorem Good.bwd (h : Good R (shape A) b w) : Good R (shape A) a (bwd R a b p w) :=
  h.mv s.fam_end.inv

theorem Good.bwd_fwd (h : Good R (shape A) a w) :
    ClosedTerms.bwd R a b p (ClosedTerms.fwd R a b p w) = w := h.mv_inv s.fam_end

theorem Good.fwd_bwd (h : Good R (shape A) b w) :
    ClosedTerms.fwd R a b p (ClosedTerms.bwd R a b p w) = w := h.inv_mv s.fam_end

/-- A term that does not use the path moves nothing. -/
theorem Good.tr_const {t : Tm S} (ht : Derivable R (tm [] t T)) (h : Good R (shape T) t w) :
    ClosedTerms.tr R t.wk.wk a b p w = w := by
  rw [ClosedTerms.tr, Exp.wk_wk_inst₂, Exp.wk_wk_inst₂]
  refine h.mv_refl fun π hπ => ?_
  have := Same.map_const s.start.regular.2 s.start s.stop s.path (ht.leaf π hπ)
  rwa [Exp.wk, Exp.wk, app_ren, app_ren] at this

/-- **Naturality.**  Moving along paths that depend on an end and a path commutes
with moving along the path. -/
theorem Good.mv_square (hk : IsFam R (pathCtx [] A a) (shape T) x y k)
    (h : Good R (shape T) (x.subst (inst₂ a (.refl a))) w) :
    ClosedTerms.mv R (x.subst (inst₂ b p)) (y.subst (inst₂ b p))
        (fun π => (k π).subst (inst₂ b p)) (ClosedTerms.tr R x a b p w) =
      ClosedTerms.tr R y a b p (ClosedTerms.mv R (x.subst (inst₂ a (.refl a)))
        (y.subst (inst₂ a (.refl a))) (fun π => (k π).subst (inst₂ a (.refl a))) w) := by
  have hA := s.start.regular.2
  have at₀ := s.sub_start
  have at₁ := s.sub_stop
  have hk₀ : IsFam R [] (shape T) (x.subst (inst₂ a (.refl a))) (y.subst (inst₂ a (.refl a)))
      (fun π => (k π).subst (inst₂ a (.refl a))) := fun π h => by
    simpa [Exp.subst] using (hk π h).subStable [] _ .nil at₀
  have hk₁ : IsFam R [] (shape T) (x.subst (inst₂ b p)) (y.subst (inst₂ b p))
      (fun π => (k π).subst (inst₂ b p)) := fun π h => by
    simpa [Exp.subst] using (hk π h).subStable [] _ .nil at₁
  have fam : ∀ {u : Tm S}, (∀ π, (shape T).At π →
      Derivable R (tm (pathCtx [] A a) (app π u) .base)) → IsFam R [] (shape T)
        (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b p)) (ClosedTerms.ap u a b p) :=
    fun hu π h => by
      have := Derivable.map .nil hA (.base .nil) s.start s.stop s.path (hu π h)
      rwa [app_subst, app_subst] at this
  have hx := fam fun π h => (hk π h).regular.2.id_inv.2.1
  have hy := fam fun π h => (hk π h).regular.2.id_inv.2.2
  rw [ClosedTerms.tr, ClosedTerms.tr, h.mv_mv hx hk₁, h.mv_mv hk₀ hy]
  refine h.mv_congr fun π hπ => ?_
  have := Same.map_square hA s.start s.stop s.path (hk π hπ)
  simp only [app_subst] at this
  exact this

end Step

end ComputationalPaths.DependentPath.ClosedTerms
