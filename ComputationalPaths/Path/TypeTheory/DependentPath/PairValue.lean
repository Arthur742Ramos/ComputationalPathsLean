/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SourceBeta
import ComputationalPaths.Path.TypeTheory.DependentPath.SourceLinks

/-!
# Values of pairs

Let `x` be a value of `a` and `y` a value of `b`.  The value of `pair a b` consists of a value `x'`
of `fst (pair a b)` and a value `y'` of `snd (pair a b)`.

* `x'` is `x`, moved back along `fstBeta`.  The link that belongs to it is the value of `fstBeta`.
* `y'` is the value of `snd (pair a b)` that `y` gives by `sndBeta` (`IsSource`).  The link that
  belongs to it is the value of `sndBeta`.

These values exist, are unique, are right for their types and are stable under restriction
(`IsPair`).  Every link between two values of pairs comes from exactly one pair of links
(`IsPair.full`, `IsPair.faithful`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-- The codes of the second component, at all stages over `c`. -/
abbrev SndCode (c : Stage S) : Type _ := ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'

/-- The type `B` as a family over the paths from `f` that does not use the path. -/
def sndFamily (T : Code c) (B : Ty S) (F : SndCode c) (f : Tm S) (x : Value c) : Family c where
  ty := T.ty
  code := T
  pt := f
  val := x
  mot := B.wk
  fam c' ρ y _ vy _ := F c' ρ y vy

section Family

variable {T : Code c} {B : Ty S} {F : SndCode c} {f : Tm S} {x : Value c}

theorem sndFamily_good (hT : (Code.sig T B F).Good)
    (hB : Derivable X.rel (.ty (T.ty :: c.world.ctx) B)) (hx : T.Rt c (.id c) f x) :
    (sndFamily T B F f x).Good where
  code := hT.1
  ty := rfl
  val := hx
  mot h := hB.wk_ty (c.world.path h).ok
  fam H := (hT.2 _ _ _ _ ((Code.rt_res_id _ _).1 H.1)).1
  fam_ty H := (hT.2 _ _ _ _ ((Code.rt_res_id _ _).1 H.1)).2.1.trans (wk_subst_cons _ _ _).symm
  fam_res H _ τ := (hT.2 _ _ _ _ ((Code.rt_res_id _ _).1 H.1)).2.2 _ τ

theorem sndFamily_res (ρ : Map c' c) : (sndFamily T B F f x).res ρ =
    sndFamily (T.res ρ) (B.subst (lift ρ.sub)) (fun c'' τ => F c'' (ρ.comp τ)) (f.subst ρ.sub)
      (x.res ρ) := by
  rw [Family.res, sndFamily, sndFamily, Code.ty_res, wk_subst_lift]

end Family

/-- The first and the second component of `pair B a b`, and the two computation rules. -/
structure IsPair (T : Code c) (B : Ty S) (F : SndCode c) (a b : Tm S) (x y x' y' : Value c)
    (l ζ : Value c.sq) : Prop where
  /-- The first component. -/
  fst : IsBack T (.fst (.pair B a b)) a (.fstBeta B a b) x x' l
  /-- The second component. -/
  snd : IsSourceBeta (sndFamily T B F (.fst (.pair B a b)) x') a (.fstBeta B a b)
    (.snd (.pair B a b)) b (.sndBeta B a b) l y y' ζ

namespace IsPair

variable {T : Code c} {B : Ty S} {F : SndCode c} {a b : Tm S} {x y x' y' : Value c}
  {l ζ : Value c.sq}

section Typing

variable (hB : Derivable X.rel (.ty (T.ty :: c.world.ctx) B)) (ha : c.world.Has a T.ty)
  (hb : c.world.Has b (B.subst (inst a)))
include hB ha hb

theorem fst_ok : c.world.Has (.fstBeta B a b) (.id T.ty (.fst (.pair B a b)) a) :=
  .fstBeta ha.regular.2 hB ha hb

theorem snd_ok : c.world.Has (.snd (.pair B a b))
    (B.wk.subst (inst₂ (.fst (.pair B a b)) (.refl (.fst (.pair B a b))))) := by
  rw [Exp.wk_inst₂]; exact .snd ha.regular.2 hB (.pair ha.regular.2 hB ha hb)

theorem beta_ok : c.world.Has (.sndBeta B a b) (.id (B.wk.subst (inst₂ a (.fstBeta B a b)))
    (.J B.wk (.fst (.pair B a b)) (.snd (.pair B a b)) a (.fstBeta B a b)) b) := by
  rw [Exp.wk_inst₂]; exact .sndBeta ha.regular.2 hB ha hb

end Typing

/-- The value of `fstBeta` is right. -/
theorem fst_right (hT : T.Good) (h : c.world.Has (.fstBeta B a b) (.id T.ty (.fst (.pair B a b)) a))
    (hx : T.Rt c (.id c) a x)
    (H : IsBack T (.fst (.pair B a b)) a (.fstBeta B a b) x x' l) :
    T.Rt c (.id c) (.fst (.pair B a b)) x' ∧
      (Code.id T (.fst (.pair B a b)) a x' x).Rt c (.id c) (.fstBeta B a b) (.path l) := by
  obtain ⟨r, r', e, e'⟩ := H.spec hT h hx
  exact ⟨r, Code.right_id.2 ⟨h, l, rfl, r', e', e ▸ hT.move_spec h r⟩⟩

section Exists

variable (hT : (Code.sig T B F).Good) (hB : Derivable X.rel (.ty (T.ty :: c.world.ctx) B))
  (hx : T.Rt c (.id c) a x) (hy : (F c (.id c) a x).Rt c (.id c) b y)
include hT hB hx hy

omit hB in
theorem types : c.world.Has a T.ty ∧ c.world.Has b (B.subst (inst a)) := by
  have h₁ := hx.has
  have h₂ := hy.has
  rw [Map.subst_id] at h₁ h₂
  rw [(hT.2 _ _ _ _ hx).2.1] at h₂
  exact ⟨h₁, h₂⟩

/-- **The value of a pair**, and the values of its two computation rules. -/
theorem «exists» : ∃ x' y' l ζ, IsPair T B F a b x y x' y' l ζ ∧
    (Code.sig T B F).Rt c (.id c) (.pair B a b) (.pair x' y') ∧
    (Code.id T (.fst (.pair B a b)) a x' x).Rt c (.id c) (.fstBeta B a b) (.path l) ∧
    ∀ {u}, IsInduction (sndFamily T B F (.fst (.pair B a b)) x') (.snd (.pair B a b)) y' a
        (.fstBeta B a b) l u →
      (Code.id (F c (.id c) a x) (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b)
        (.snd (.pair B a b))) b u y).Rt c (.id c) (.sndBeta B a b) (.path ζ) := by
  obtain ⟨ha, hb⟩ := types hT hx hy
  obtain ⟨x', l, H, -⟩ := IsBack.exists hT.1 (fst_ok hB ha hb) hx
  obtain ⟨hx', hl⟩ := fst_right hT.1 (fst_ok hB ha hb) hx H
  have hD := sndFamily_good hT hB hx'
  obtain ⟨y', ζ, K, hy', hζ⟩ := IsSourceBeta.exists hD hl (snd_ok hB ha hb) (beta_ok hB ha hb) hy
  obtain ⟨Y, κ, R⟩ := IsRefl.exists (h := hD.has) hD.code hD.ty hD.val
  exact ⟨x', y', l, ζ, ⟨H, K⟩, Code.right_sig.2 ⟨.pair ha.regular.2 hB ha hb, x', y', rfl, hx',
    hy' R⟩, hl, hζ⟩

theorem unique {x₂ y₂ : Value c} {l₂ ζ₂ : Value c.sq} (H : IsPair T B F a b x y x' y' l ζ)
    (H' : IsPair T B F a b x y x₂ y₂ l₂ ζ₂) : x' = x₂ ∧ y' = y₂ ∧ l = l₂ ∧ ζ = ζ₂ := by
  obtain ⟨ha, hb⟩ := types hT hx hy
  obtain ⟨h₁, h₂⟩ := H
  obtain ⟨h₁', h₂'⟩ := H'
  obtain ⟨rfl, rfl⟩ := h₁.unique hT.1 h₁'
  obtain ⟨hx', hl⟩ := fst_right hT.1 (fst_ok hB ha hb) hx h₁
  obtain ⟨rfl, rfl⟩ := h₂.unique (sndFamily_good hT hB hx') hl (snd_ok hB ha hb) h₂'
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem res (H : IsPair T B F a b x y x' y' l ζ) (ρ : Map c' c) :
    IsPair (T.res ρ) (B.subst (lift ρ.sub)) (fun c'' τ => F c'' (ρ.comp τ)) (a.subst ρ.sub)
      (b.subst ρ.sub) (x.res ρ) (y.res ρ) (x'.res ρ) (y'.res ρ) (l.res ρ.sq) (ζ.res ρ.sq) := by
  obtain ⟨ha, hb⟩ := types hT hx hy
  obtain ⟨hx', hl⟩ := fst_right hT.1 (fst_ok hB ha hb) hx H.fst
  refine ⟨H.fst.res hT.1 ρ, ?_⟩
  have := H.snd.res (sndFamily_good hT hB hx') hl (snd_ok hB ha hb) (beta_ok hB ha hb) hy ρ
  rw [sndFamily_res] at this
  exact this

end Exists

/-! ## Links between pairs -/

section Links

variable {T : Code c.sq} {F : SndCode c.sq}

/-- The codes of the second component on one side. -/
def _root_.ComputationalPaths.DependentPath.SndCode.side (F : SndCode c.sq) (i : Bool) :
    SndCode c := fun c' τ => F c' ((c.side i).comp τ)

theorem _root_.ComputationalPaths.DependentPath.sndFamily_side (f : Tm S) (x : Value c.sq)
    (i : Bool) : (sndFamily T B F f x).side i =
      sndFamily (T.res (c.side i)) B (F.side i) f (x.res (c.side i)) := by
  rw [Family.side, sndFamily, sndFamily, T.side_ty]; rfl

theorem _root_.ComputationalPaths.DependentPath.Code.sig_side (i : Bool) :
    (Code.sig T B F).res (c.side i) = .sig (T.res (c.side i)) B (F.side i) := by
  rw [Code.res, Stage.sub_side, lift_var, Exp.subst_var]; rfl

theorem _root_.ComputationalPaths.DependentPath.IsSourceBeta.source {D D₁ : Family c}
    {b q s t σ : Tm S} {z : Value c.sq} {y y' : Value c} {ζ : Value c.sq}
    (H : IsSourceBeta D b q s t σ z y y' ζ) (e : D = D₁) :
    ∃ h hq Y κ y₁ l v W m e, IsSource D₁ h (b := b) (q := q) hq s t σ z y Y κ y₁ l v W m e y' := by
  subst e
  obtain ⟨h, hq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H, -⟩ := H
  exact ⟨h, hq, _, _, _, _, _, _, _, _, H.source⟩

variable (hT : (Code.sig T B F).Good) (hB : Derivable X.rel (.ty (T.ty :: c.world.ctx) B))
include hT hB

/-- **Every link between pairs comes from links between the components.** -/
theorem full {x y x' y' : Bool → Value c} {l ζ : Bool → Value c.sq}
    (hx : ∀ i, (T.res (c.side i)).Rt c (.id c) a (x i))
    (hy : ∀ i, (F.side i c (.id c) a (x i)).Rt c (.id c) b (y i))
    (H : ∀ i, IsPair (T.res (c.side i)) B (F.side i) a b (x i) (y i) (x' i) (y' i) (l i) (ζ i))
    {r r' : Value c.sq} (hr : T.Rt c.sq (.id _) (.fst (.pair B a b)) r)
    (hr' : (F c.sq (.id _) (.fst (.pair B a b)) r).Rt c.sq (.id _) (.snd (.pair B a b)) r')
    (e : ∀ i, r.res (c.side i) = x' i) (e' : ∀ i, r'.res (c.side i) = y' i) :
    ∃ z w L ζ', IsPair (c := c.sq) T B F a b z w r r' L ζ' ∧ T.Rt c.sq (.id _) a z ∧
      (F c.sq (.id _) a z).Rt c.sq (.id _) b w ∧ (∀ i, z.res (c.side i) = x i) ∧
        ∀ i, w.res (c.side i) = y i := by
  obtain rfl : x' = fun i => r.res (c.side i) := funext fun i => (e i).symm
  have hTs := fun i => (T.sig_side (B := B) (F := F) i) ▸ hT.res (c.side i)
  obtain ⟨ha, hb⟩ := types (hTs true) (hx true) (hy true)
  rw [T.side_ty] at ha
  have hβ := fst_ok (c := c.sq) hB ha hb
  obtain ⟨z, L, B₁, hz, sz⟩ := IsBack.full hT.1 hβ (fun i => (H i).fst) hr e
  have hL := (fst_right (c := c.sq) hT.1 hβ hz B₁).2
  have eL : ∀ i, L.res (c.first i) = l i := fun i => by
    have := B₁.res hT.1 (c.side i)
    rw [Stage.sub_side, Exp.subst_var, Exp.subst_var, Exp.subst_var, e, sz] at this
    exact (this.unique (hT.1.res _).nice (H i).fst).2
  obtain rfl : l = fun i => L.res (c.first i) := funext fun i => (eL i).symm
  have hD := sndFamily_good hT hB hr
  have K := fun i => (H i).snd.source (sndFamily_side _ _ i).symm
  choose h hq Y κ y₁ l₁ v W m e₁ K using K
  have hs := snd_ok (c := c.sq) hB ha hb
  have hσ := beta_ok (c := c.sq) hB ha hb
  obtain ⟨w, _, _, _, _, _, _, _, _, K', hw, sw⟩ := IsSource.full hD hL hs hσ (h := h true)
    (hq := hq true) K (fun _ => hr') e'
  obtain ⟨y'', ζ', K'', -⟩ := IsSourceBeta.exists hD hL hs hσ hw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, J⟩ := K''.source rfl
  obtain rfl := (K'.unique hD hL J).2.2.2.2.2.2.2.2
  exact ⟨z, w, L, ζ', ⟨B₁, K''⟩, hz, hw, sz, sw⟩

/-- **Links with the same sides and the same pair are equal.** -/
theorem faithful {x y x₂ y₂ r r' : Value c.sq} {L ζ L₂ ζ₂ : Value c.sq.sq}
    (hx : T.Rt c.sq (.id _) a x) (hy : (F c.sq (.id _) a x).Rt c.sq (.id _) b y)
    (hx₂ : T.Rt c.sq (.id _) a x₂)
    (H : IsPair (c := c.sq) T B F a b x y r r' L ζ)
    (H' : IsPair (c := c.sq) T B F a b x₂ y₂ r r' L₂ ζ₂)
    (e : ∀ i, x.res (c.side i) = x₂.res (c.side i))
    (e' : ∀ i, y.res (c.side i) = y₂.res (c.side i)) : x = x₂ ∧ y = y₂ := by
  obtain ⟨ha, hb⟩ := types hT hx hy
  have hβ := fst_ok (c := c.sq) hB ha hb
  obtain rfl := IsBack.faithful hT.1 hβ H.fst H'.fst e
  obtain ⟨-, rfl⟩ := H.fst.unique hT.1 H'.fst
  obtain ⟨hr, hL⟩ := fst_right (c := c.sq) hT.1 hβ hx H.fst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, J⟩ := H.snd.source rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, J'⟩ := H'.snd.source rfl
  exact ⟨rfl, IsSource.faithful (sndFamily_good hT hB hr) hL (snd_ok (c := c.sq) hB ha hb)
    (beta_ok (c := c.sq) hB ha hb) J J' e'⟩

end Links

end IsPair

end ComputationalPaths.DependentPath
