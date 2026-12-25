/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.IdentityFamily
import ComputationalPaths.Path.TypeTheory.DependentPath.OperationValues
import ComputationalPaths.Path.TypeTheory.DependentPath.TermValue

/-!
# The value of the eta step of a pair

Let `P` send a value of `t` to the value of `pair (fst t) (snd t)` (`IsEtaMap`).  Links between
pairs come from exactly one pair of links, so `P` is bijective on links (`IsEtaMap.full`,
`IsEtaMap.faithful`).

The value of the eta step `q` of `s` is the link for which the triangle rule holds (`IsEta`).  The
rule fixes the value of the path that the map `t ↦ pair (fst t) (snd t)` makes of `q`.  This path
is made by path induction into an identity type, so its value determines the link `P z`, where `z`
is the value of `q` (`IdentityFamily.lean`), and `P z` determines `z`.  So the value of the eta step
exists, is unique, and is stable under restriction.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-- `P` sends a value of `t` to the value of `pair (fst t) (snd t)`. -/
structure IsEtaMap (T : Code c) (B : Ty S) (F : SndCode c)
    (P : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c') : Prop where
  /-- The value is that of a pair. -/
  pair : ∀ {c' : Stage S} (ρ : Map c' c) {t : Tm S} {x y : Value c'},
    ((Code.sig T B F).res ρ).Rt c' (.id c') t (.pair x y) → ∃ x' y' l ζ,
      P c' ρ t (.pair x y) = .pair x' y' ∧ IsPair (T.res ρ) (B.subst (lift ρ.sub))
        (fun c'' τ => F c'' (ρ.comp τ)) (.fst t) (.snd t) x y x' y' l ζ
  /-- It commutes with restriction. -/
  res : ∀ {c' c'' : Stage S} (ρ : Map c' c) (τ : Map c'' c') {t : Tm S} {v : Value c'},
    ((Code.sig T B F).res ρ).Rt c' (.id c') t v →
      P c'' (ρ.comp τ) (t.subst τ.sub) (v.res τ) = (P c' ρ t v).res τ

namespace IsEtaMap

variable {T : Code c} {B : Ty S} {F : SndCode c}
  {P : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c'} (K : IsEtaMap T B F P)
  (hT : (Code.sig T B F).Good) (hB : Derivable X.rel (.ty (T.ty :: c.world.ctx) B)) {s : Tm S}

theorem _root_.ComputationalPaths.DependentPath.Code.sig_pr : (Code.sig T B F).res c.pr =
    .sig (T.res c.pr) B (fun c'' τ => F c'' (c.pr.comp τ)) := by
  rw [Code.res, Stage.sub_pr, lift_var, Exp.subst_var]

omit K in
include hT hB in
theorem pr_good : (Code.sig (T.res c.pr) B (fun c'' τ => F c'' (c.pr.comp τ))).Good ∧
    Derivable X.rel (.ty ((T.res c.pr).ty :: c.sq.world.ctx) B) := by
  refine ⟨Code.sig_pr (F := F) ▸ hT.res c.pr, ?_⟩
  rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hB

include K in
/-- `P` over the stage itself. -/
theorem pair_id {t : Tm S} {x y : Value c} (h : (Code.sig T B F).Rt c (.id c) t (.pair x y)) :
    ∃ x' y' l ζ, P c (.id c) t (.pair x y) = .pair x' y' ∧
      IsPair T B F (.fst t) (.snd t) x y x' y' l ζ := by
  have := K.pair (.id c) (h.cast (Code.res_id _))
  rwa [Code.res_id, Stage.sub_id, lift_var, Exp.subst_var] at this

include K hT hB

/-- **`P` is full on links.** -/
theorem full {m y : Value c} {p : Value c.sq} (hm : (Code.sig T B F).Rt c (.id c) s m)
    (hy : (Code.sig T B F).Rt c (.id c) s y)
    (hp : ((Code.sig T B F).res c.pr).Rt _ (.id _) (.pair B (.fst s) (.snd s)) p)
    (e₀ : p.res (c.side false) = P c (.id c) s m) (e₁ : p.res (c.side true) = P c (.id c) s y) :
    ∃ z, ((Code.sig T B F).res c.pr).Rt _ (.id _) s z ∧ z.res (c.side false) = m ∧
      z.res (c.side true) = y ∧ P c.sq c.pr s z = p := by
  obtain ⟨hT', hB'⟩ := pr_good hT hB
  rw [Code.sig_pr] at hp ⊢
  obtain ⟨hs, m₁, m₂, rfl, hm₁, hm₂⟩ := Code.right_sig.1 hm
  obtain ⟨-, y₁, y₂, rfl, hy₁, hy₂⟩ := Code.right_sig.1 hy
  obtain ⟨-, r, r', rfl, hr, hr'⟩ := Code.right_sig.1 hp
  obtain ⟨m₁', m₂', l₀, ζ₀, E₀, H₀⟩ := K.pair_id hm
  obtain ⟨y₁', y₂', l₁, ζ₁, E₁, H₁⟩ := K.pair_id hy
  obtain ⟨a₀, b₀⟩ := Value.res_pair_inj' (e₀.trans E₀)
  obtain ⟨a₁, b₁⟩ := Value.res_pair_inj' (e₁.trans E₁)
  have eT : ∀ i, (T.res c.pr).res (c.side i) = T := T.pr_side
  obtain ⟨z₁, z₂, L, ζ, H, h₁, h₂, s₁, s₂⟩ := IsPair.full hT' hB' (a := .fst s) (b := .snd s)
    (x := fun i => bif i then y₁ else m₁) (y := fun i => bif i then y₂ else m₂)
    (x' := fun i => bif i then y₁' else m₁') (y' := fun i => bif i then y₂' else m₂')
    (l := fun i => bif i then l₁ else l₀) (ζ := fun i => bif i then ζ₁ else ζ₀)
    (by rintro (_ | _)
        · exact hm₁.cast (eT _)
        · exact hy₁.cast (eT _))
    (by rintro (_ | _)
        · exact hm₂
        · exact hy₂)
    (by rintro (_ | _)
        · rw [eT]; exact H₀
        · rw [eT]; exact H₁) hr hr'
    (by rintro (_ | _)
        · exact a₀
        · exact a₁)
    (by rintro (_ | _)
        · exact b₀
        · exact b₁)
  have hz : (Code.sig (T.res c.pr) B (fun c'' τ => F c'' (c.pr.comp τ))).Rt c.sq (.id _) s
      (.pair z₁ z₂) := Code.right_sig.2 ⟨by
    rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hs, z₁, z₂, rfl, h₁, h₂⟩
  refine ⟨.pair z₁ z₂, hz, congrArg₂ Value.pair (s₁ false) (s₂ false),
    congrArg₂ Value.pair (s₁ true) (s₂ true), ?_⟩
  obtain ⟨u, u', l, ζ', E, H'⟩ := K.pair c.pr (hz.cast Code.sig_pr)
  rw [Stage.sub_pr, lift_var, Exp.subst_var] at H'
  obtain ⟨rfl, rfl, -, -⟩ := H'.unique hT' hB' h₁ h₂ H
  exact E

/-- **`P` is faithful on links.** -/
theorem faithful {z z' : Value c.sq} (hz : ((Code.sig T B F).res c.pr).Rt _ (.id _) s z)
    (hz' : ((Code.sig T B F).res c.pr).Rt _ (.id _) s z')
    (e : ∀ i, z.res (c.side i) = z'.res (c.side i)) (E : P c.sq c.pr s z = P c.sq c.pr s z') :
    z = z' := by
  obtain ⟨hT', hB'⟩ := pr_good hT hB
  rw [Code.sig_pr] at hz hz'
  obtain ⟨-, x, y, rfl, hx, hy⟩ := Code.right_sig.1 hz
  obtain ⟨-, x₂, y₂, rfl, hx₂, hy₂⟩ := Code.right_sig.1 hz'
  obtain ⟨r, r', l, ζ, E₁, H₁⟩ := K.pair c.pr (hz.cast Code.sig_pr)
  obtain ⟨_, _, l₂, ζ₂, E₂, H₂⟩ := K.pair c.pr (hz'.cast Code.sig_pr)
  rw [E₁, E₂] at E
  obtain ⟨rfl, rfl⟩ := Value.pair.inj E
  rw [Stage.sub_pr, lift_var, Exp.subst_var] at H₁ H₂
  have e' := fun i => Value.res_pair_inj (e i)
  obtain ⟨rfl, rfl⟩ := IsPair.faithful hT' hB' hx hy hx₂ H₁ H₂ (fun i => (e' i).1)
    fun i => (e' i).2
  rfl

end IsEtaMap

namespace IsEta

variable {T : Code c} {B : Ty S} {F : SndCode c}
  {P : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c'} (K : IsEtaMap T B F P)
  (hT : (Code.sig T B F).Good) (hB : Derivable X.rel (.ty (T.ty :: c.world.ctx) B))
  {D : Family c} (hD : D.Good) (eD : D.code = .sig T B F) {a₀ H u₀} {d q s β τ : Tm S}
  {x y w : Value c} (I : IsIdFamily D (.sig T B F) a₀ H u₀ P)
  (eH : H.subst (inst₂ s q) = .pair B (.fst s) (.snd s))
  (hy : (Code.sig T B F).Rt c (.id c) s y)
  (hQ : (Code.id (.sig T B F) a₀ (.pair B (.fst s) (.snd s)) u₀ (P c (.id c) s y)).Good)
include K hT hB hD eD I hQ

include eH hy in
/-- The value of the eta step exists. -/
theorem «exists» (hq : c.world.Has q (.id D.ty D.pt s))
    (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (hx : ∀ {Y κ}, IsRefl hD.has D.code D.val Y κ →
      (D.fam c (.id c) D.pt (.refl D.pt) D.val (.path κ)).Rt c (.id c) d x)
    (hτ : c.world.Has τ (.id (.id (.sig T.ty B) a₀ (.pair B (.fst s) (.snd s)))
      (.J D.mot D.pt d s q) β))
    (hw : (Code.id (.sig T B F) a₀ (.pair B (.fst s) (.snd s)) u₀ (P c (.id c) s y)).Rt c (.id c)
      β w) :
    ∃ z, IsEta (.sig T B F) D d x s q y
      (.id (.sig T B F) a₀ (.pair B (.fst s) (.snd s)) u₀ (P c (.id c) s y)) β τ w z := by
  obtain ⟨Y, κ, R⟩ := IsRefl.exists (h := hD.has) hD.code hD.ty hD.val
  obtain ⟨e, w', l', W, m, J⟩ := InductionOver.exists hD R hd (hx R)
  obtain ⟨v, l, hv, rv, -⟩ := IsBack.exists hQ hτ hw
  obtain ⟨-, v, rfl, -⟩ := Code.right_id.1 rv
  rw [← eH] at rv
  obtain ⟨p, hp, p₀, p₁, k⟩ := I.exists hD J hq rv
  have hY : ((Code.sig T B F).res (c.back hD.has)).Rt _ (.id _) (.var 1) Y :=
    R.rt.cast (by rw [eD])
  have hm : (Code.sig T B F).Rt c (.id c) s (Y.res (c.at hD.has hq)) :=
    ((hT.res _).res_right hY (c.at hD.has hq)).cast (Code.back_at _ _ _).symm
  have e₀ : p.res (c.side false) = P c (.id c) s (Y.res (c.at hD.has hq)) := by
    rw [p₀, ← K.res _ _ hY, Stage.back_at]; rfl
  obtain ⟨z, hz, z₀, z₁, E⟩ := K.full hT hB hm hy (hp.cast' rfl rfl |> (eH ▸ ·)) e₀ p₁
  have r : (Code.id (.sig T B F) D.pt s D.val y).Rt c (.id c) q (.path z) := by
    refine Code.right_id.2 ⟨by rw [← eD, hD.ty]; exact hq, z, rfl, hz, z₁, ?_⟩
    rw [z₀, ← eD]; exact R.mv hD.ty hq
  exact ⟨z, r, _, l, k (by rw [eD]; exact r) E, hv⟩

/-- It is unique. -/
theorem unique {z z' : Value c.sq} (h : IsEta (.sig T B F) D d x s q y
      (.id (.sig T B F) a₀ (.pair B (.fst s) (.snd s)) u₀ (P c (.id c) s y)) β τ w z)
    (h' : IsEta (.sig T B F) D d x s q y
      (.id (.sig T B F) a₀ (.pair B (.fst s) (.snd s)) u₀ (P c (.id c) s y)) β τ w z') :
    z = z' := by
  obtain ⟨r, v, l, j, b⟩ := h
  obtain ⟨r', v', l', j', b'⟩ := h'
  obtain ⟨rfl, -⟩ := b.unique hQ b'
  have E := I.unique hD (by rwa [eD]) (by rwa [eD]) j j'
  obtain ⟨-, _, e, hz, z₁, z₀⟩ := Code.right_id.1 r
  obtain rfl := Value.path.inj e
  obtain ⟨-, _, e, hz', z₁', z₀'⟩ := Code.right_id.1 r'
  obtain rfl := Value.path.inj e
  refine K.faithful hT hB hz hz' ?_ E
  rintro (_ | _)
  · exact hT.mv_unique z₀ z₀'
  · exact z₁.trans z₁'.symm

omit K hT hB hD eD I hQ in
/-- It is stable under restriction. -/
theorem res {G Q : Code c} (hG : (Code.id G D.pt s D.val y).Good) (hD : D.Good) (eD : D.code = G)
    (hQ : Q.Good) {z : Value c.sq} (h : IsEta G D d x s q y Q β τ w z) (ρ : Map c' c) :
    IsEta (G.res ρ) (D.res ρ) (d.subst ρ.sub) (x.res ρ) (s.subst ρ.sub) (q.subst ρ.sub) (y.res ρ)
      (Q.res ρ) (β.subst ρ.sub) (τ.subst ρ.sub) (w.res ρ) (z.res ρ.sq) := by
  obtain ⟨r, v, l, j, b⟩ := h
  exact ⟨hG.res_right r ρ, _, _, j.res hD (by rwa [eD]) ρ, b.res hQ ρ⟩

end IsEta

end ComputationalPaths.DependentPath
