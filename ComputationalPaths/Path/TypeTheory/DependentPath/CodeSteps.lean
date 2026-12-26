/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Links

/-!
# The statements for points, families, pairs and paths

The eight statements of `Below` for the codes of the base, of families, of types of pairs and of
types of paths, from the statements for the parts of these codes.  Functions are in
the files `FunctionCovers.lean`, `FunctionLift.lean` and `FunctionFill.lean`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Code

/-! ## The base -/

section Base

variable {A : Ty S} {a b p : Tm S} {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)}

theorem combExt_base : (base : Code c.sq).CombExt := by
  rintro t _ _ ⟨D, rfl, -⟩ ⟨D', rfl, -⟩ h h'
  refine congrArg Value.dots (Corners.comb_ext ?_ fun k => ?_)
  · exact Value.dots.inj ((Value.res_dots_side (c := c) false D).symm.trans
      (h.trans (Value.res_dots_side (c := c) false D')))
  · exact Value.dots.inj ((Value.res_dots_part (c := c.sq) (fun e : Bool => (k, e)) D).symm.trans
      ((h' k).trans (Value.res_dots_part (c := c.sq) (fun e : Bool => (k, e)) D')))

theorem comb_base : (base : Code c.sq).Comb := by
  rintro t _ E ⟨D, rfl, hD⟩ hE e
  choose F eF pF using hE
  obtain ⟨G, g, g'⟩ := Corners.exists_comb D F fun k => by
    have := e k
    rw [eF k, Stage.tip, Stage.dot, Stage.dot, Value.res_dots_part, Value.res_dots_part] at this
    exact Value.dots.inj this
  refine ⟨.dots G, ⟨G, rfl, ?_⟩, ?_, fun k => ?_⟩
  · exact (congrArg (fun D => D.pt.1) g).trans hD
  · rw [Value.res_dots_side, g]
  · rw [eF k, ← g' k]; exact Value.res_dots_part (c := c.sq) _ _

theorem ext_base : (base : Code c.sq).Ext := by
  rintro e t _ ⟨D, rfl, hD⟩
  exact ⟨_, ⟨D.along Prod.fst, rfl, hD⟩, Value.res_dots_side (c := c) e (D.along Prod.fst),
    Value.flat_dots.2 rfl⟩

theorem extUnique_base : (base : Code c.sq).ExtUnique := by
  rintro e t _ _ ⟨D, rfl, -⟩ ⟨D', rfl, -⟩ f f' h
  have f := (Value.flat_dots (c := c)).1 f
  have f' := (Value.flat_dots (c := c)).1 f'
  have h := (Value.res_dots_side (c := c) e D).symm.trans
    (h.trans (Value.res_dots_side (c := c) e D'))
  refine congrArg Value.dots (f.symm.trans (Eq.trans ?_ f'))
  have := congrArg (Corners.along (Prod.fst : c.corners × Bool → c.corners)) (Value.dots.inj h)
  have k : ∀ {D : Spots c.world (c.corners × Bool)}, D.along (fun k => (k.1, false)) = D →
      D.along (fun k => (k.1, false)) = (D.along fun k => (k, e)).along Prod.fst := fun {D} f =>
    congrArg (Corners.along fun k : c.corners × Bool => (k.1, e)) f
  rw [k f, k f']; exact this

theorem pathExt_base : (base : Code (c.path h)).PathExt h hp := by
  rintro u _ _ ⟨D, rfl, -⟩ ⟨D', rfl, -⟩ e e'
  refine congrArg Value.dots (Corners.lift_unique h hp (Value.dots.inj e) fun k => ?_)
  have := e' k
  rw [Stage.dot, Value.res_dots_part, Value.res_dots_part] at this
  exact Value.dots.inj this

theorem full_base : (base : Code (c.path h)).Full h hp := by
  intro u x L H HL e
  obtain ⟨k₀⟩ := c.ne
  obtain ⟨D, rfl, hD⟩ := H
  choose E eE pE using HL
  obtain ⟨F, eF, eF'⟩ := Corners.lift_corners h hp D E
    (fun k => Subtype.ext ((pE k).trans (pE _).symm)) fun k => by
      have := e k
      rw [eE k, Stage.dot, Value.res_dots_part] at this
      exact Value.dots.inj this
  refine ⟨.dots F, ⟨F, rfl, ?_⟩, congrArg Value.dots eF, fun k => ?_⟩
  · exact (congrArg (fun D => D.pt.1) (eF' k₀)).trans (pE k₀)
  · rw [eE k, ← eF' k]; exact Value.res_dots_part _ _

theorem lift_base : (base : Code (c.path h)).Lift h hp := by
  intro u x hu H
  obtain ⟨D, rfl, hD⟩ := H
  obtain ⟨Y, κ, s⟩ := Corners.StdLift.exists (hp := hp) hu D hD
  exact ⟨.dots Y, .dots κ, ⟨Y, rfl, s.pt_lift⟩, ⟨κ, rfl, s.pt_cyl⟩,
    (Value.res_dots_side _ _).trans (congrArg _ s.start),
    (Value.res_dots_side _ _).trans (congrArg _ s.end), ⟨_, _, _, rfl, rfl, rfl, s⟩⟩

theorem unique_base : (base : Code (c.path h)).Unique h hp := by
  intro u x Y Y' κ κ' H H'
  obtain ⟨D, Z, μ, rfl, rfl, rfl, s⟩ := H.std
  obtain ⟨D', Z', μ', e, rfl, rfl, s'⟩ := H'.std
  obtain rfl := Value.dots.inj e
  exact ⟨congrArg _ (s.unique s').1, congrArg _ (s.unique s').2⟩

end Base

/-! ## Families -/

section Fam

variable {A : Ty S} {a b p : Tm S} {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)}
  {F : S.Sym} {t : Tm S}

theorem combExt_fam : (fam F t : Code c.sq).CombExt :=
  fun hx hy _ _ => hx.2.trans hy.2.symm

theorem right_fam {F : S.Sym} {t s : Tm S} : (fam F t : Code c).Rt c (.id c) s .star ↔
    c.world.Has s (.fam F t) := by
  constructor
  · rintro ⟨h, -⟩; rwa [Map.subst_id] at h
  · intro h; exact ⟨by rwa [Map.subst_id], rfl⟩

theorem comb_fam : (fam F t : Code c.sq).Comb :=
  fun hx hE _ => ⟨.star, right_fam.2 (hx.has_var rfl), hx.2.symm, fun k => (hE k).2.symm⟩

theorem ext_fam : (fam F t : Code c.sq).Ext :=
  fun _ _ _ hx => ⟨.star, right_fam.2 (hx.has_var rfl), hx.2.symm, .star⟩

theorem extUnique_fam : (fam F t : Code c.sq).ExtUnique :=
  fun _ _ _ _ hx hy _ _ _ => hx.2.trans hy.2.symm

theorem pathExt_fam : (fam F t : Code (c.path h)).PathExt h hp :=
  fun hx hy _ _ => hx.2.trans hy.2.symm

theorem full_fam : (fam F t : Code (c.path h)).Full h hp :=
  fun hx hL _ => ⟨.star, right_fam.2 ((hL c.ne.some).has_var rfl), hx.2.symm,
    fun k => (hL k).2.symm⟩

theorem lift_fam : (fam F t : Code (c.path h)).Lift h hp := by
  intro u x hu hx
  obtain rfl := hx.2
  refine ⟨.star, .star, right_fam.2 hu, right_fam.2 ?_, rfl, rfl, trivial⟩
  have g : ((fam F t : Code (c.path h)).res (c.at h hp)).Good := trivial
  exact ((g.res_var hx (ρ := c.pr) rfl).cast (res_res _ _ _).symm).has_id

theorem unique_fam : (fam F t : Code (c.path h)).Unique h hp :=
  fun H H' => ⟨H.right.2.trans H'.right.2.symm, H.cyl.2.trans H'.cyl.2.symm⟩

end Fam

/-! ## Pairs -/

section Sig

variable {A : Ty S} {a b p : Tm S} {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)}

theorem combExt_sig {A : Code c.sq} {B₀ : Ty S} {B} (hA : A.Nice)
    (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice) : (sig A B₀ B).CombExt := by
  intro t x y hx hy h h'
  obtain ⟨-, x₁, x₂, rfl, r₁, r₂⟩ := right_sig.1 hx
  obtain ⟨-, y₁, y₂, rfl, s₁, s₂⟩ := right_sig.1 hy
  obtain rfl := hA.comb_ext r₁ s₁ (Value.res_pair_inj h).1 fun k => (Value.res_pair_inj (h' k)).1
  obtain rfl := (hB _ _ _ _ r₁).comb_ext r₂ s₂ (Value.res_pair_inj h).2 fun k =>
    (Value.res_pair_inj (h' k)).2
  rfl

/-- The code of the second component along a map that keeps the terms. -/
theorem Good.snd_var {A : Code c} {B₀ : Ty S} {B} (h : (Code.sig A B₀ B).Good) {t : Tm S}
    {x : Value c} (hx : A.Rt c (.id c) t x) {ρ : Map c' c} (e : ρ.sub = .var) :
    B c' ρ t (x.res ρ) = (B c (.id c) t x).res ρ := by
  have := h.snd_res hx ρ
  rwa [Map.comp_id, e, Exp.subst_var] at this

theorem comb_sig {A : Code c.sq} {B₀ : Ty S} {B} (hT : (sig A B₀ B).Good) (hA : A.Nice)
    (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice) : (sig A B₀ B).Comb := by
  intro t x E hx hE e
  obtain ⟨ht, x₁, x₂, rfl, r₁, r₂⟩ := (right_sig_res _).1 hx
  have hE' := fun k => (right_sig_res _).1 (hE k)
  choose _ E₁ E₂ eE s₁ s₂ using hE'
  obtain ⟨y₁, h₁, e₁, e₁'⟩ := hA.comb r₁ s₁ fun k => by
    have := e k; rw [eE k] at this; exact (Value.res_pair_inj this).1
  subst e₁
  obtain ⟨y₂, h₂, e₂, e₂'⟩ := (hB _ _ _ _ h₁).comb (r₂.cast (hT.snd_var h₁ rfl).symm)
    (fun k => (s₂ k).cast (by rw [← hT.snd_var h₁ rfl, e₁' k])) fun k => by
      have := e k; rw [eE k] at this; exact (Value.res_pair_inj this).2
  refine ⟨.pair y₁ y₂, right_sig.2 ⟨?_, _, _, rfl, h₁, h₂⟩, Value.res_pair_eq rfl e₂, fun k =>
    (Value.res_pair_eq (e₁' k) (e₂' k)).trans (eE k).symm⟩
  rwa [Stage.sub_side, Exp.subst_var] at ht

theorem ext_sig {A : Code c.sq} {B₀ : Ty S} {B} (hT : (sig A B₀ B).Good) (hA : A.Nice)
    (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice) : (sig A B₀ B).Ext := by
  intro e t x H
  obtain ⟨h, x₁, x₂, rfl, H₁, H₂⟩ := (right_sig_res _).1 H
  obtain ⟨y₁, r₁, rfl, s₁⟩ := hA.ext e H₁
  obtain ⟨y₂, r₂, rfl, s₂⟩ := (hB _ _ _ _ r₁).ext e (H₂.cast (hT.snd_var r₁ rfl).symm)
  refine ⟨_, Code.right_sig.2 ⟨?_, _, _, rfl, r₁, r₂⟩, rfl, s₁, s₂⟩
  rwa [Stage.sub_side, Exp.subst_var] at h

theorem extUnique_sig {A : Code c.sq} {B₀ : Ty S} {B} (hA : A.Nice)
    (hB : ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice) : (sig A B₀ B).ExtUnique := by
  intro e t x y hx hy f f' h
  obtain ⟨-, x₁, x₂, rfl, r₁, r₂⟩ := right_sig.1 hx
  obtain ⟨-, y₁, y₂, rfl, s₁, s₂⟩ := right_sig.1 hy
  obtain rfl := hA.ext_unique e r₁ s₁ f.1 f'.1 (Value.res_pair_inj h).1
  obtain rfl := (hB _ _ _ _ r₁).ext_unique e r₂ s₂ f.2 f'.2 (Value.res_pair_inj h).2
  rfl

variable {T : Code (c.path h)} {B₀ : Ty S} {B}

theorem pathExt_sig (hA : T.Nice) (hB : ∀ c' ρ t x, T.Rt c' ρ t x → (B c' ρ t x).Nice) :
    (sig T B₀ B).PathExt h hp := by
  intro t x y hx hy h₁ h'
  obtain ⟨-, x₁, x₂, rfl, r₁, r₂⟩ := right_sig.1 hx
  obtain ⟨-, y₁, y₂, rfl, s₁, s₂⟩ := right_sig.1 hy
  obtain rfl := hA.path_ext h hp r₁ s₁ (Value.res_pair_inj h₁).1 fun k =>
    (Value.res_pair_inj (h' k)).1
  obtain rfl := (hB _ _ _ _ r₁).path_ext h hp r₂ s₂ (Value.res_pair_inj h₁).2 fun k =>
    (Value.res_pair_inj (h' k)).2
  rfl

theorem full_sig (hT : (sig T B₀ B).Good) (hA : T.Nice)
    (hB : ∀ c' ρ t x, T.Rt c' ρ t x → (B c' ρ t x).Nice) : (sig T B₀ B).Full h hp := by
  intro u x L H HL e
  obtain ⟨-, x₁, x₂, rfl, H₁, H₂⟩ := (right_sig_res _).1 H
  have HL' := fun k => (right_sig_res _).1 (HL k)
  choose _ L₁ L₂ eL R₁ R₂ using HL'
  obtain ⟨Y₁, r₁, e₁, e₁'⟩ := hA.full h hp (u := .fst u) (x := x₁) (L := L₁) H₁ R₁ fun k => by
    have := e k; rw [eL k] at this; exact (Value.res_pair_inj this).1
  have n₁ := hT.snd_res r₁ (c.at h hp)
  rw [Map.comp_id, e₁] at n₁
  obtain ⟨Y₂, r₂, e₂, e₂'⟩ := (hB _ _ _ _ r₁).full h hp (u := .snd u) (x := x₂) (L := L₂)
    (H₂.cast n₁.symm) (fun k => (R₂ k).cast (by rw [← hT.snd_var r₁ rfl, e₁' k])) fun k => by
      have := e k; rw [eL k] at this; exact (Value.res_pair_inj this).2
  exact ⟨.pair Y₁ Y₂, Code.right_sig.2 ⟨(HL c.ne.some).has_var rfl, _, _, rfl, r₁, r₂⟩,
    Value.res_pair_eq e₁ e₂, fun k => (Value.res_pair_eq (e₁' k) (e₂' k)).trans (eL k).symm⟩

/-- The code of the second component at the end of a lift. -/
theorem sig_link (hT : (sig T B₀ B).Good) {u : Tm S} {Y₁ : Value (c.path h)} {κ₁ : Value c.sq}
    (hY : T.Rt _ (.id _) (.fst u) Y₁)
    (hκ : T.Rt _ ((c.at h hp).comp c.pr) (.fst (u.subst (inst₂ b p))) κ₁)
    (e : κ₁.res (c.side false) = Y₁.res (c.at h hp)) :
    (B c.sq ((c.at h hp).comp c.pr) (.fst (u.subst (inst₂ b p))) κ₁).res (c.bits false false) =
      (B _ (.id _) (.fst u) Y₁).atEnd hp := by
  have n₁ := hT.snd_res hY (c.at h hp)
  have n₃ := (hT.2 _ _ _ _ hκ).2.2 _ (c.side false)
  rw [Map.assoc, Stage.pr_side, Map.comp_id, Stage.sub_side, Exp.subst_var, e] at n₃
  rw [Map.comp_id] at n₁
  rw [Stage.bits_same, ← res_res, atEnd, ← res_res, ← n₃]
  exact congrArg (Code.res · c.pr) n₁

theorem lift_sig (hT : (sig T B₀ B).Good) (hA : T.Nice)
    (hB : ∀ c' ρ t x, T.Rt c' ρ t x → (B c' ρ t x).Nice) : (sig T B₀ B).Lift h hp := by
  intro u x hu H
  obtain ⟨-, x₁, x₂, rfl, H₁, H₂⟩ := (right_sig_res _).1 H
  obtain ⟨tA, tB⟩ := hu.regular.2.sig_inv
  obtain ⟨Y₁, κ₁, I₁⟩ := hA.lift h hp (u := .fst u) (x := x₁) (.fst tA tB hu) H₁
  have hκ := (rt_res_id _ _).1 I₁.link
  have g := hB _ _ _ _ I₁.rt
  have g' := hB _ _ _ _ hκ
  have et := (hT.2 _ _ _ _ I₁.rt).2.1
  have n₂ := (hT.2 _ _ _ _ hκ).2.2 _ (c.side true)
  rw [Map.assoc, Stage.pr_side, Map.comp_id, Stage.sub_side, Exp.subst_var, I₁.end] at n₂
  have n₃ := sig_link hT I₁.rt hκ I₁.start
  -- move the second component back, and lift it from there
  obtain ⟨e, r, rfl, E⟩ := g'.ext true (x := x₂) (H₂.cast n₂.symm)
  obtain ⟨Y₂, l, I₂⟩ := g.lift h hp (u := .snd u) (x := e.res (c.side false))
    (by rw [et]; exact .snd tA tB hu) ((g'.good.res_var r (ρ := c.side false) rfl).cast (by
      have := congrArg (Code.res · (c.side false)) n₃
      rw [atEnd_side, res_res, Stage.bits_side] at this
      exact this.symm))
  -- compose the two connections
  obtain ⟨κ₂, C⟩ := (g'.res (c.bits₃ false false true)).comp_exists
    (t := .snd (u.subst (inst₂ b p))) (x := l) (y := e)
    (I₂.link.cast (by rw [res_res, Stage.bits_fst]; exact n₃))
    (r.cast (by rw [res_res, Stage.bits_snd, Stage.bits_id, res_id])) I₂.end
  have r₂ := (C.right (g'.good.res _)).cast (T := B c.sq ((c.at h hp).comp c.pr)
    (.fst (u.subst (inst₂ b p))) κ₁) (by
    rw [res_res, Stage.bits_out, Stage.bits_id, res_id]; rfl)
  refine ⟨.pair Y₁ Y₂, .pair κ₁ κ₂, right_sig.2 ⟨hu, _, _, rfl, I₁.rt, I₂.rt⟩,
    (right_sig_res _).2 ⟨?_, _, _, rfl, I₁.link, r₂⟩,
    congrArg₂ Value.pair I₁.start (C.start.trans I₂.start), congrArg₂ Value.pair I₁.end C.end, ?_⟩
  · have := (((hT.res (c.at h hp)).res_var H (ρ := c.pr) rfl).cast (res_res _ _ _).symm).has_id
    rwa [ty_res] at this
  · refine ⟨x₁, _, Y₁, Y₂, κ₁, κ₂, e, l, rfl, rfl, rfl, I₁.rt, hκ, I₁.std, r, rfl, E, ?_, ?_⟩
    · have := I₂; rw [IsLift, rel_res] at this; exact this
    · rw [rel_res] at C; exact C

theorem unique_sig (hA : T.Nice)
    (hB : ∀ c' ρ t x, T.Rt c' ρ t x → (B c' ρ t x).Nice) : (sig T B₀ B).Unique h hp := by
  intro u x Y Y' κ κ' H H'
  obtain ⟨_, _, s, e, x₁, x₂, Y₁, Y₂, κ₁, κ₂, f, l, rfl, rfl, rfl, rY, rκ, s₁, rf, rfl, ff, L, C⟩ :=
    H
  obtain ⟨_, _, s', e', x₁', x₂', Y₁', Y₂', κ₁', κ₂', f', l', ex, rfl, rfl, rY', rκ', s₁', rf', ef,
    ff', L', C'⟩ := H'
  obtain ⟨rfl, rfl⟩ := Value.pair.inj ex
  obtain ⟨rfl, rfl⟩ := hA.lift_unique h hp (u := .fst u) (x := x₁)
    ⟨rY, (rt_res_id _ _).2 rκ, (Value.res_pair_inj s).1, (Value.res_pair_inj' e).1, s₁⟩
    ⟨rY', (rt_res_id _ _).2 rκ', (Value.res_pair_inj s').1, (Value.res_pair_inj' e').1, s₁'⟩
  have g' := hB _ _ _ _ rκ
  obtain rfl := g'.ext_unique true rf rf' ff ff' ef.symm
  obtain ⟨rfl, rfl⟩ := (hB _ _ _ _ rY).lift_unique h hp (u := .snd u)
    (by rw [IsLift, rel_res]; exact L) (by rw [IsLift, rel_res]; exact L')
  obtain rfl := (g'.res (c.bits₃ false false true)).comp_unique
    (t := .snd (u.subst (inst₂ b p))) (by rw [rel_res]; exact C) (by rw [rel_res]; exact C')
  exact ⟨rfl, rfl⟩

end Sig

/-! ## Paths -/

section Id

variable {A : Code c.sq} {a b : Tm S} {v w : Value c.sq}

/-- Right values of a path are equal if they are equal on one side. -/
theorem side_unique (_ : (id A a b v w).Good) (hA : A.Nice) (e : Bool) {t : Tm S}
    {x y : Value c.sq}
    (hx : (id A a b v w).Rt _ (.id _) t x) (hy : (id A a b v w).Rt _ (.id _) t y)
    (h : x.res (c.side e) = y.res (c.side e)) : x = y := by
  obtain ⟨-, z, rfl, h₁, h₂, h₃⟩ := right_id.1 hx
  obtain ⟨-, z', rfl, h₁', h₂', h₃'⟩ := right_id.1 hy
  exact congrArg Value.path ((hA.res c.sq.pr).box_ext e h₁ h₁' (Value.res_path_inj h)
    (hA.mv_unique h₃ h₃') (h₂.trans h₂'.symm))

/-- A right value of a path on one side extends to both sides. -/
theorem side_exists (hT : (id A a b v w).Good) (hA : A.Nice) (e : Bool) {t : Tm S} {x : Value c}
    (H : ((id A a b v w).res (c.side e)).Rt _ (.id _) t x) :
    ∃ y, (id A a b v w).Rt _ (.id _) t y ∧ y.res (c.side e) = x := by
  rw [Code.res, Code.right_id] at H
  obtain ⟨h, z, rfl, H₁, H₂, H₃⟩ := H
  simp only [Code.ty_res, Stage.sub_side, Exp.subst_var] at h H₁ H₃
  obtain ⟨m, hm, rm⟩ := hA.mv_exists h hT.2.1
  have hi := hm.res hT.1 (c.side e)
  simp only [Stage.sub_side, Exp.subst_var] at hi
  have ei := (hA.res _).mv_unique H₃ hi
  obtain ⟨Z, r, e₁, e₂, e₃⟩ := (hA.res c.sq.pr).box e (t := b) (z := z) (v := m) (w := w)
    (by rw [Code.res_res] at H₁ ⊢; exact H₁) (by rw [Code.pr_side]; exact rm)
    (by rw [Code.pr_side]; exact hT.2.2) ei H₂
  exact ⟨.path Z, Code.right_id.2 ⟨h, Z, rfl, r, e₃, e₂ ▸ hm⟩, congrArg Value.path e₁⟩

/-- The two corners of a tooth, as two copies of one corner. -/
def _root_.ComputationalPaths.DependentPath.Stage.two (c : Stage S) :
    Map (c.on Unit).sq (c.on Bool) := ⟨.id _, Prod.snd⟩

/-- The inverse of `two`. -/
def _root_.ComputationalPaths.DependentPath.Stage.two' (c : Stage S) :
    Map (c.on Bool) (c.on Unit).sq := ⟨.id _, fun e => ((), e)⟩

theorem combExt_id (hT : (id A a b v w).Good) (hA : A.Nice) : (id A a b v w).CombExt :=
  fun hx hy h _ => side_unique hT hA false hx hy h

theorem comb_id (hT : (id A a b v w).Good) (hA : A.Nice) : (id A a b v w).Comb := by
  intro t x E hx hE e
  obtain ⟨y, hy, ey⟩ := side_exists hT hA false hx
  refine ⟨y, hy, ey, fun k => ?_⟩
  have key : (y.res (c.tooth k)).res c.two = (E k).res c.two := by
    refine side_unique (c := c.on Unit) (A := (A.res (c.tooth k)).res c.two)
      ((hT.res (c.tooth k)).res c.two) ((hA.res _).res _) false
      ((hT.res (c.tooth k)).res_var (hT.res_var hy (ρ := c.tooth k) rfl) (ρ := c.two) rfl)
      ((hT.res (c.tooth k)).res_var (hE k) (ρ := c.two) rfl) ?_
    have := e k
    rw [← ey] at this
    refine ((Value.res_res _ c.two _).trans (Value.res_res y (c.tooth k) _)).trans
      (Eq.trans ?_ (Value.res_res (E k) c.two _).symm)
    exact (Value.res_res y (c.side false) (c.dot k)).symm.trans this.symm
  have := congrArg (Value.res · c.two') key
  rwa [Value.res_res _ c.two, Value.res_res _ c.two, show c.two.comp c.two' = .id _ from rfl,
    Value.res_id, Value.res_id] at this

theorem ext_id (hT : (id A a b v w).Good) (hA : A.Nice) : (id A a b v w).Ext := by
  intro e t x H
  obtain ⟨y, hy, ey⟩ := side_exists hT hA e H
  obtain ⟨-, z, rfl, -⟩ := right_id.1 hy
  exact ⟨_, hy, ey, .path z⟩

theorem extUnique_id (hT : (id A a b v w).Good) (hA : A.Nice) : (id A a b v w).ExtUnique :=
  fun e _ _ _ hx hy _ _ h => side_unique hT hA e hx hy h

end Id

section IdPath

variable {A₀ : Ty S} {a₀ b₀ p : Tm S} {h₀ : c.world.Has a₀ A₀} {hp : c.world.Has p (.id A₀ a₀ b₀)}
  {A : Code (c.path h₀)} {a b u : Tm S} {v w : Value (c.path h₀)}

/-- Two right values of a path are equal if their restrictions to an end are. -/
theorem path_unique (hA : A.Nice) (hp : c.world.Has p (.id A₀ a₀ b₀)) {Y Y' : Value (c.path h₀)}
    (H : (Code.id A a b v w).Rt _ (.id _) u Y) (H' : (Code.id A a b v w).Rt _ (.id _) u Y')
    (e : Y.res (c.at h₀ hp) = Y'.res (c.at h₀ hp)) : Y = Y' := by
  obtain ⟨h, z, rfl, H₁, H₂, H₃⟩ := Code.right_id.1 H
  obtain ⟨-, z', rfl, H₁', H₂', H₃'⟩ := Code.right_id.1 H'
  refine congrArg Value.path ((hA.res _).link_ext h₀ hp H₁ H₁' (Value.res_path_inj e) ?_)
  rintro (_ | _)
  · exact hA.mv_unique H₃ H₃'
  · exact H₂.trans H₂'.symm

/-- A right value of a path lifts. -/
theorem path_exists (hT : (Code.id A a b v w).Good) (hA : A.Nice) {x : Value c}
    (h : (c.path h₀).world.Has u (.id A.ty a b))
    (H : ((Code.id A a b v w).res (c.at h₀ hp)).Rt c (.id c) (u.subst (inst₂ b₀ p)) x) :
    ∃ Y, (Code.id A a b v w).Rt _ (.id _) u Y ∧ Y.res (c.at h₀ hp) = x := by
  rw [Code.res, Code.right_id] at H
  obtain ⟨-, z, rfl, H₁, H₂, H₃⟩ := H
  obtain ⟨m, hm, rm⟩ := hA.mv_exists h hT.2.1
  have em := (hA.res _).mv_unique H₃ (hm.res hT.1 (c.at h₀ hp))
  obtain ⟨Z, rZ, e₀, e₁, e⟩ := (hA.res (c.path h₀).pr).full_link h₀ hp (W := m) (W' := w) (r := z)
    (rm.cast (pr_side _ _)) (hT.2.2.cast (pr_side _ _))
    (H₁.cast (by rw [res_res, res_res, Stage.pr_at])) em H₂
  exact ⟨.path Z, Code.right_id.2 ⟨h, Z, rfl, rZ, e₁, e₀ ▸ hm⟩, congrArg Value.path e⟩

theorem pathExt_id (hA : A.Nice) : (Code.id A a b v w).PathExt h₀ hp :=
  fun hx hy h _ => path_unique hA hp hx hy h

theorem full_id (hT : (Code.id A a b v w).Good) (hA : A.Nice) :
    (Code.id A a b v w).Full h₀ hp := by
  intro u x L H HL e
  have h : (c.path h₀).world.Has u (.id A.ty a b) := (HL c.ne.some).has_var rfl
  obtain ⟨Y, r, eY⟩ := path_exists hT hA h H
  refine ⟨Y, r, eY, fun k => ?_⟩
  refine path_unique (c := c.on Unit) (h₀ := h₀) (hA.res _) hp
    (hT.res_var r (ρ := (c.path h₀).dot k) rfl)
    (HL k) ?_
  refine Eq.trans ?_ (e k).symm
  rw [← eY]
  exact (Value.res_res Y _ _).trans ((congrArg Y.res (Stage.part_at h₀ hp _)).trans
    (Value.res_res Y _ _).symm)

theorem lift_id (hT : (Code.id A a b v w).Good) (hA : A.Nice) :
    (Code.id A a b v w).Lift h₀ hp := by
  intro u x hu H
  obtain ⟨Y, r, rfl⟩ := path_exists hT hA hu H
  refine ⟨Y, (Y.res (c.at h₀ hp)).res c.pr, r, ?_, ?_, ?_, trivial⟩
  · exact ((hT.res _).res_var H rfl).cast (Code.res_res _ _ _).symm
  · rw [Value.res_res, Stage.pr_side, Value.res_id]
  · rw [Value.res_res, Stage.pr_side, Value.res_id]

theorem unique_id (hT : (Code.id A a b v w).Good) (hA : A.Nice) :
    (Code.id A a b v w).Unique h₀ hp := by
  intro u x Y Y' κ κ' H H'
  obtain rfl : κ = κ' := side_unique (hT.res ((c.at h₀ hp).comp c.pr)) (hA.res _) true H.link
    H'.link
    (H.end.trans H'.end.symm)
  exact ⟨path_unique hA hp H.rt H'.rt (H.start.symm.trans H'.start), rfl⟩

end IdPath

end Code

end ComputationalPaths.DependentPath
