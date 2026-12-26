/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CornerMoves
import ComputationalPaths.Path.TypeTheory.DependentPath.DescentCodes
import ComputationalPaths.Path.TypeTheory.DependentPath.LinkComposites
import ComputationalPaths.Path.TypeTheory.DependentPath.LoopsAtNumerals

/-!
# From the value at a numeral to the value at a number

Let `t` be a term that depends on a number, and let `x` be a value of `t[k]` for the numeral `k`.
If there is a path from `k` to `b`, then `x` gives a value of `t[b]` that does not depend on this
path.

* `NumFam`: the term `t`, its type, and the codes of the type.
* `NumFam.val`: the value of `t[b]`.  For one path from `k` to `b` at each corner there is a value
  by `Spread`, and by descent (`Code.glue`) these values come from one value.
* `NumFam.val_right`, `NumFam.val_res`: it is right, and commutes with restriction.
* `NumFam.link`: the link from the value at `k` to the given value `x`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-- There is a path from the numeral `k` to `b`. -/
abbrev IsNum (Δ : World S X.rel) (k : Nat) (b : Tm S) : Prop :=
  ∃ p, Δ.Has p (.id .nat (numeral S k) b)

theorem IsNum.sub {Δ Δ' : World S X.rel} {k : Nat} {b : Tm S} (h : IsNum Δ k b)
    (θ : World.Hom Δ' Δ) : IsNum Δ' k (b.subst θ.sub) :=
  let ⟨_, hp⟩ := h; ⟨_, hp.sub' θ (by rw [Exp.subst, Exp.subst, numeral_subst])⟩

theorem IsNum.has {Δ : World S X.rel} {k : Nat} {b : Tm S} (h : IsNum Δ k b) : Δ.Has b .nat :=
  let ⟨_, hp⟩ := h; hp.regular.2.id_inv.2.2

theorem IsNum.numeral {Δ : World S X.rel} (hN : S.Numbers) (k : Nat) : IsNum Δ k (numeral S k) :=
  have h := Derivable.numeral hN Δ.ok k; ⟨_, .refl h.regular.2 h⟩

theorem IsNum.succ {Δ : World S X.rel} {k : Nat} {b : Tm S} (h : IsNum Δ k b) (hN : S.Numbers) :
    IsNum Δ (k + 1) (.succ b) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨_, Loops.ap_ok (.succ hN) hp⟩

/-- The paths from the numeral `k` to `b`, in all later worlds. -/
noncomputable def numChoice {Δ : World S X.rel} {k : Nat} {b : Tm S} (h : IsNum Δ k b) :
    Choice Δ where
  Ok θ p := World.Has _ p (.id .nat (numeral S k) (b.subst θ.sub))
  pick {Δ'} θ := Classical.epsilon fun p => Δ'.Has p (.id .nat (numeral S k) (b.subst θ.sub))
  pick_ok θ := Classical.epsilon_spec (h.sub θ)
  ok_res h σ := h.sub' σ (by rw [Exp.subst, Exp.subst, numeral_subst, World.Hom.subst_comp])

theorem numChoice_res {Δ Δ' : World S X.rel} {k : Nat} {b : Tm S} (h : IsNum Δ k b)
    (θ : World.Hom Δ' Δ) : (numChoice h).res θ = numChoice (h.sub θ) := by
  unfold numChoice Choice.res
  congr 1
  · funext Γ τ p; exact congrArg (fun b => Γ.Has p (.id .nat _ b)) (World.Hom.subst_comp b θ τ)
  · funext Γ τ
    exact congrArg (fun b => Classical.epsilon fun p => Γ.Has p (.id .nat (numeral S k) b))
      (World.Hom.subst_comp b θ τ)

/-- A term that depends on a number, with the codes of its type at the numbers of one value. -/
structure NumFam (c : Stage S) where
  /-- The dependent type, with one more variable. -/
  mot : Ty S
  /-- The term, with one more variable. -/
  tm : Tm S
  /-- The codes of the type. -/
  fam : ∀ c' : Stage S, Map c' c → Tm S → Code c'

namespace NumFam

/-- The term at `b`. -/
abbrev term (D : NumFam c) (ρ : Map c' c) (b : Tm S) : Tm S := D.tm.subst (cons b ρ.sub)

/-- The same family, seen from a later stage. -/
def res (D : NumFam c) (σ : Map c' c) : NumFam c' :=
  ⟨D.mot.subst (lift σ.sub), D.tm.subst (lift σ.sub), fun c'' ρ => D.fam c'' (σ.comp ρ)⟩

/-- The family, for the numbers with the value `k`, as a family over the paths from `k`. -/
def spread (D : NumFam c) (k : Nat) : Spread c :=
  ⟨.nat, numeral S k, D.mot, D.tm, fun c' ρ b _ => D.fam c' ρ b⟩

/-- The parts fit together. -/
structure Good (D : NumFam c) (k : Nat) : Prop where
  /-- There are numbers. -/
  num : S.Numbers
  /-- The term is typed. -/
  has : ∀ {c' : Stage S} {ρ : Map c' c} {b : Tm S}, IsNum c'.world k b →
    c'.world.Has (D.term ρ b) (D.mot.subst (cons b ρ.sub))
  /-- The codes are good. -/
  good : ∀ {c' : Stage S} {ρ : Map c' c} {b : Tm S}, IsNum c'.world k b → (D.fam c' ρ b).Good
  /-- They are codes of the type. -/
  fam_ty : ∀ {c' : Stage S} {ρ : Map c' c} {b : Tm S}, IsNum c'.world k b →
    (D.fam c' ρ b).ty = D.mot.subst (cons b ρ.sub)
  /-- They commute with restriction. -/
  fam_res : ∀ {c' : Stage S} {ρ : Map c' c} {b : Tm S}, IsNum c'.world k b →
    ∀ {c'' : Stage S} (τ : Map c'' c'), D.fam c'' (ρ.comp τ) (b.subst τ.sub) = (D.fam c' ρ b).res τ

variable {D : NumFam c} {k : Nat}

theorem spread_path {ρ : Map c' c} {b p : Tm S} : (D.spread k).Path ρ b p ↔
    c'.world.Has p (.id .nat (numeral S k) b) := by
  change World.Has _ p (.id .nat ((numeral S k).subst ρ.sub) b) ↔ _
  rw [numeral_subst]

theorem Good.spread (hD : D.Good k) : (D.spread k).Good where
  has := .numeral hD.num c.world.ok k
  fam h := hD.good ⟨_, spread_path.1 (h (Classical.arbitrary _))⟩
  fam_ty h := hD.fam_ty ⟨_, spread_path.1 (h (Classical.arbitrary _))⟩
  fam_res h _ τ := hD.fam_res ⟨_, spread_path.1 (h (Classical.arbitrary _))⟩ τ
  conn hp hq := by
    have := connected_of_numeral hD.num (spread_path.1 hp) (spread_path.1 hq)
    change ∃ t, World.Has _ t (.id (.id .nat ((numeral S k).subst _) _) _ _)
    rw [numeral_subst]; exact this
  conn₂ {c' ρ b p q t t'} ht ht' := by
    change World.Has _ t (.id (.id .nat ((numeral S k).subst _) _) _ _) at ht
    change World.Has _ t' (.id (.id .nat ((numeral S k).subst _) _) _ _) at ht'
    change ∃ s, World.Has _ s (.id (.id (.id .nat ((numeral S k).subst _) _) _ _) _ _)
    rw [numeral_subst] at ht ht' ⊢
    exact conn₂_numeral hD.num ht ht'

theorem res_term {σ : Map c' c} {ρ : Map c'' c'} {b : Tm S} :
    (D.res σ).term ρ b = D.term (σ.comp ρ) b := Spread.res_term (D := D.spread 0) b

theorem res_mot {σ : Map c' c} {ρ : Map c'' c'} {b : Tm S} :
    (D.res σ).mot.subst (cons b ρ.sub) = D.mot.subst (cons b (σ.comp ρ).sub) := by
  change (D.mot.subst (lift σ.sub)).subst (cons b ρ.sub) = _
  rw [Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact wk_subst_cons _ _ _

theorem res_spread {σ : Map c' c} : (D.spread k).res σ = (D.res σ).spread k := by
  change Spread.mk _ ((numeral S k).subst σ.sub) _ _ _ = Spread.mk _ _ _ _ _
  rw [numeral_subst]; rfl

theorem Good.res (hD : D.Good k) (σ : Map c' c) : (D.res σ).Good k where
  num := hD.num
  has {_ ρ b} h := by
    have := hD.has (ρ := σ.comp ρ) h
    rwa [← res_term, ← res_mot] at this
  good h := hD.good h
  fam_ty h := by
    exact (hD.fam_ty h).trans res_mot.symm
  fam_res h _ τ := by
    change D.fam _ (σ.comp _) _ = _
    rw [← Map.assoc]; exact hD.fam_res h τ

/-! ## The value over the path variable -/

/-- `W` is the lift of the value `x` at the numeral to the path variable. -/
def IsOver (D : NumFam c) (k : Nat) (x : Value c) (h : c.world.Has (numeral S k) .nat)
    (W : Value (c.path h)) (κ : Value c.sq) : Prop :=
  IsLift h (.refl h.regular.2 h) (D.fam (c.path h) (c.back h) (.var 1))
    ((D.fam c (.id c) (numeral S k)).res c.pr) (D.term (c.back h) (.var 1)) x W κ

variable {x : Value c} {h : c.world.Has (numeral S k) .nat} {W W' : Value (c.path h)}
  {κ κ' : Value c.sq}

theorem var_num (h : c.world.Has (numeral S k) .nat) : IsNum (c.path h).world k (.var 1) :=
  ⟨.var 0, by
    have := World.Hom.path_ok h
    rwa [← World.Hom.subst_back _ h, ← World.Hom.subst_back _ h, numeral_subst] at this⟩

theorem atEnd_eq (hD : D.Good k) (h : c.world.Has (numeral S k) .nat) :
    (D.fam (c.path h) (c.back h) (.var 1)).atEnd (.refl h.regular.2 h) =
      (D.fam c (.id c) (numeral S k)).res c.pr := by
  rw [Code.atEnd, ← Code.res_res, ← hD.fam_res (var_num h)]; rfl

theorem term_at_base (D : NumFam c) (h : c.world.Has (numeral S k) .nat) :
    (D.term (c.back h) (.var 1)).subst (inst₂ (numeral S k) (.refl (numeral S k))) =
      D.term (.id c) (numeral S k) :=
  Spread.term_res (D := D.spread k) (ρ := c.back h) (.var 1) (c.base h)

namespace IsOver

theorem «exists» (hD : D.Good k)
    (hx : (D.fam c (.id c) (numeral S k)).Rt c (.id c) (D.term (.id c) (numeral S k)) x) :
    ∃ (h : c.world.Has (numeral S k) .nat) (W : Value (c.path h)) (κ : Value c.sq),
      D.IsOver k x h W κ := by
  have h : c.world.Has (numeral S k) .nat := .numeral hD.num c.world.ok k
  have hv := var_num h
  obtain ⟨W, κ, H⟩ := (hD.good (ρ := c.back h) hv).lift h (.refl h.regular.2 h)
    (u := D.term (c.back h) (.var 1)) (x := x) (by rw [hD.fam_ty hv]; exact hD.has hv) (by
      rw [term_at_base]
      refine hx.cast ?_
      rw [← hD.fam_res hv]; rfl)
  rw [atEnd_eq hD] at H
  exact ⟨h, W, κ, H⟩

theorem unique (hD : D.Good k) (H : D.IsOver k x h W κ) (H' : D.IsOver k x h W' κ') :
    W = W' ∧ κ = κ' := by
  rw [IsOver, ← atEnd_eq hD h] at H H'
  exact (hD.good (var_num h)).lift_unique h _ H H'

theorem over (H : D.IsOver k x h W κ) : (D.spread k).Over h W := H.rt

theorem link_right (H : D.IsOver k x h W κ) :
    ((D.fam c (.id c) (numeral S k)).res c.pr).Rt _ (.id _)
    (D.term (.id c) (numeral S k)) κ := by
  have := H.link; rwa [term_at_base] at this

theorem res (hD : D.Good k) (H : D.IsOver k x h W κ) (σ : Map c' c)
    (h' : c'.world.Has (numeral S k) .nat) (m : Map (c'.path h') (c.path h))
    (hm : m.sub = lift (lift σ.sub)) (hm' : m.fn = σ.fn) :
    (D.res σ).IsOver k (x.res σ) h' (W.res m) (κ.res σ.sq) := by
  rw [IsOver, ← atEnd_eq hD h] at H
  have hb : (c.back h).comp m = σ.comp (c'.back h') := Map.ext (World.Hom.ext (funext fun i => by
    change m.sub (i + 2) = _
    rw [hm]; exact (World.Hom.subst_back (σ.sub i) h').symm)) hm'
  have hv : (Exp.var 1 : Tm S).subst m.sub = .var 1 := by change m.sub 1 = _; rw [hm]; rfl
  have := H.res_of (hD.good (var_num h)).nice σ (A₁ := .nat) rfl (numeral_subst _ k)
    (numeral_subst _ k) (by rw [Exp.subst, numeral_subst])
    (u₁ := (D.res σ).term (c'.back h') (.var 1)) (by
      rw [res_term, ← hm, ← hb]
      exact (Spread.term_res (D := D.spread k) (ρ := c.back h) (.var 1) m).trans
        (congrArg (D.term _) hv)) h' (.refl h'.regular.2 h') m hm hm'
  rw [← hD.fam_res (var_num h), hb, hv] at this
  rw [IsOver, ← atEnd_eq (hD.res σ)]
  exact this

end IsOver

/-! ## The value at a number -/

section Val

variable {b : Tm S}

/-- The values for one path from the numeral to `b` at each corner. -/
noncomputable def choiceVal (D : NumFam c) (k : Nat) (x : Value c) (hb : IsNum c.world k b) :
    ChoiceVal c :=
  ChoiceVal.full (fun _ ρ P => .the fun y => ∃ (h : c.world.Has (numeral S k) .nat)
    (W : Value (c.path h)) (κ : Value c.sq), D.IsOver k x h W κ ∧
      (D.spread k).IsSpread h W ρ (b.subst ρ.sub) (fun i => (P i).getD (.var 0)) y) (numChoice hb)

/-- The value `x` is right at the numeral `k`. -/
abbrev At (D : NumFam c) (k : Nat) (x : Value c) : Prop :=
  (D.fam c (.id c) (numeral S k)).Rt c (.id c) (D.term (.id c) (numeral S k)) x

theorem choiceVal_spec (hD : D.Good k) (hb : IsNum c.world k b) {ρ : Map c' c}
    {P : c'.corners → Option (Tm S)} (hP : (numChoice hb).Full c' ρ P)
    (H : D.IsOver k x h W κ) : (D.spread k).IsSpread h W ρ (b.subst ρ.sub)
      (fun i => (P i).getD (.var 0)) (D.choiceVal k x hb c' ρ P) := by
  have hp : ∀ i, (D.spread k).Path ρ (b.subst ρ.sub) ((P i).getD (.var 0)) := fun i => by
    obtain ⟨q, e, hq⟩ := hP i
    rw [e]; exact spread_path.2 hq
  obtain ⟨y, hy⟩ := Spread.IsSpread.exists hD.spread H.over hp
  have : D.choiceVal k x hb c' ρ P = y := by
    rw [choiceVal, ChoiceVal.full, if_pos hP]
    refine Value.the_eq ⟨h, W, κ, H, hy⟩ ?_
    rintro y' ⟨h', W', κ', H', hy'⟩
    obtain ⟨rfl, -⟩ := H.unique hD H'
    exact hy'.unique hD.spread hy
  rw [this]; exact hy

theorem choiceVal_fam (hD : D.Good k) (hx : D.At k x) (hb : IsNum c.world k b) :
    IsFam (D.fam c (.id c) b).Rt (D.term (.id c) b) (numChoice hb).Full (D.choiceVal k x hb) := by
  obtain ⟨h, W, κ, H⟩ := IsOver.exists hD hx
  refine ⟨fun {c' ρ P} hP => ?_, fun {c' c'' ρ P} hP τ => ?_⟩
  · have := (choiceVal_spec hD hb hP H).right
    rw [← Code.rt_res_id, ← hD.fam_res hb]
    refine Eq.mp (congrArg (fun t => Code.Rt _ _ _ t _) ?_) this
    exact (Spread.term_res (D := D.spread k) (ρ := .id c) b ρ).symm
  · have h₁ := choiceVal_spec hD hb (hP.res τ) H
    have h₂ := (choiceVal_spec hD hb hP H).res hD.spread τ
    rw [← Map.subst_comp] at h₂
    refine h₁.unique hD.spread ?_
    convert h₂ using 2 with i
    obtain ⟨q, e, -⟩ := hP (τ.fn i)
    change ((P (τ.fn i)).map _).getD _ = _
    rw [e]; rfl

theorem choiceVal_res (hD : D.Good k) (hx : D.At k x) (hb : IsNum c.world k b) (σ : Map c' c) :
    (D.res σ).choiceVal k (x.res σ) (hb.sub σ.map) = (D.choiceVal k x hb).res σ := by
  obtain ⟨h, W, κ, H⟩ := IsOver.exists hD hx
  have key : ∀ {D' : Spread c'} (_ : (D.spread k).res σ = D'), ∃ (h' : c'.world.Has D'.pt D'.ty)
      (m : Map (c'.path h') (c.path h)), m.sub = lift (lift σ.sub) ∧ m.fn = σ.fn ∧
        ∀ {c'' : Stage S} {ρ : Map c'' c'} {b : Tm S} {P : c''.corners → Tm S} {y : Value c''},
          (D.spread k).IsSpread h W (σ.comp ρ) b P y → D'.IsSpread h' (W.res m) ρ b P y := by
    rintro _ rfl
    exact ⟨_, Stage.over h σ, Stage.over_sub h σ, rfl, fun h => h.base⟩
  obtain ⟨h', m, hm, hm', K⟩ := key res_spread
  have H' := H.res hD σ h' m hm hm'
  funext c'' ρ P
  by_cases hP : (numChoice (hb.sub σ.map)).Full c'' ρ P
  · have h₁ := choiceVal_spec (hD.res σ) (hb.sub σ.map) hP H'
    have hP' : (numChoice hb).Full c'' (σ.comp ρ) P := by
      rw [← numChoice_res hb] at hP; exact hP
    have h₂ := K (choiceVal_spec hD hb hP' H)
    rw [Map.subst_comp] at h₂
    exact h₁.unique (hD.res σ).spread h₂
  · have hP' : ¬ (numChoice hb).Full c'' (σ.comp ρ) P := by
      rw [← numChoice_res hb] at hP; exact hP
    exact (if_neg hP).trans (if_neg hP').symm

/-- **The value of the term at the number `b`**, if `x` is the value at the numeral `k` and there is
a path from `k` to `b`. -/
noncomputable def val (D : NumFam c) (k : Nat) (x : Value c) (b : Tm S) : Value c :=
  open Classical in if hb : IsNum c.world k b then
    (D.fam c (.id c) b).glue (numChoice hb) (D.term (.id c) b) (D.choiceVal k x hb) c (.id c)
      (noChoice _)
  else .star

theorem glues (hD : D.Good k) (hx : D.At k x) (hb : IsNum c.world k b) :
    (D.fam c (.id c) b).Glues (numChoice hb) (D.term (.id c) b) (D.choiceVal k x hb) :=
  (hD.good hb).glues (choiceVal_fam hD hx hb)

theorem val_right (hD : D.Good k) (hx : D.At k x) (hb : IsNum c.world k b) :
    (D.fam c (.id c) b).Rt c (.id c) (D.term (.id c) b) (D.val k x b) := by
  have := (glues hD hx hb).fam.right (Code.no_some (.id c))
  rw [Map.subst_id] at this
  rw [val, dif_pos hb]; exact this

theorem val_res (hD : D.Good k) (hx : D.At k x) (hb : IsNum c.world k b) (σ : Map c' c) :
    (D.res σ).val k (x.res σ) (b.subst σ.sub) = (D.val k x b).res σ := by
  have G := glues hD hx hb
  rw [val, dif_pos (hb.sub σ.map), val, dif_pos hb, ← G.fam.nat (Code.no_some (.id c)) σ]
  have g := G.res σ (ρ := .id c') (P := noChoice _) (Code.no_some _)
  rw [Map.comp_id] at g
  refine Eq.trans ?_ g
  rw [choiceVal_res hD hx, ← numChoice_res hb σ.map, ← hD.fam_res hb,
    show (D.term (.id c) b).subst σ.sub = D.term σ (b.subst σ.sub) from
      Spread.term_res (D := D.spread k) (ρ := .id c) b σ]
  rw [show (D.res σ).term (.id c') (b.subst σ.sub) = D.term σ (b.subst σ.sub) from
    (res_term (D := D) (σ := σ) (ρ := .id c')).trans (by rw [Map.comp_id])]
  exact congrArg (fun m => Code.glue (D.fam c' m (b.subst σ.sub)) ((numChoice hb).res σ.map)
    (D.term σ (b.subst σ.sub)) ((D.choiceVal k x hb).res σ) c' (.id c') (noChoice _))
      (Map.comp_id σ)

end Val

/-! ## The link at the numeral -/

section Link

/-- The link from the lift of `x` to `x`. -/
noncomputable def overLink (D : NumFam c) (k : Nat) (x : Value c) : Value c.sq :=
  .the fun κ => ∃ (h : c.world.Has (numeral S k) .nat) (W : Value (c.path h)), D.IsOver k x h W κ

theorem overLink_eq (hD : D.Good k) (H : D.IsOver k x h W κ) : D.overLink k x = κ :=
  Value.the_eq ⟨h, W, H⟩ fun _ ⟨_, _, H'⟩ => (H'.unique hD H).2

open Classical in
/-- The link from the value of the term at `b` to the value for the path `p` from the numeral to
`b`: at the start no path is chosen, and at the end `p` is chosen. -/
noncomputable def startAt (D : NumFam c) (k : Nat) (x : Value c) (b p : Tm S) : Value c.sq :=
  if hb : IsNum c.world k b then
    (D.fam c (.id c) b).glue (numChoice hb) (D.term (.id c) b) (D.choiceVal k x hb) c.sq c.pr
      (bothChoice (noChoice _) fun _ => some p)
  else .star

/-- The link from the value of the term at the numeral to the lift of `x`. -/
noncomputable abbrev startLink (D : NumFam c) (k : Nat) (x : Value c) : Value c.sq :=
  D.startAt k x (numeral S k) (.refl (numeral S k))

/-- **The link from the value at the numeral to the given value.** -/
noncomputable def link (D : NumFam c) (k : Nat) (x : Value c) : Value c.sq :=
  (D.fam c (.id c) (numeral S k)).link (D.term (.id c) (numeral S k)) (D.startLink k x)
    (D.overLink k x)

variable {b p : Tm S}

theorem some_path (hb : IsNum c.world k b) (hp : c.world.Has p (.id .nat (numeral S k) b)) :
    (numChoice hb).Some c.sq c.pr (bothChoice (noChoice _) fun _ => some p) := by
  rintro ⟨i, _ | _⟩ q e
  · cases e
  · cases e
    change World.Has _ _ (.id .nat _ (b.subst c.pr.sub))
    rw [Stage.sub_pr, Exp.subst_var]
    exact hp

theorem startAt_eq (hb : IsNum c.world k b) : D.startAt k x b p =
    (D.fam c (.id c) b).glue (numChoice hb) (D.term (.id c) b) (D.choiceVal k x hb) c.sq c.pr
      (bothChoice (noChoice _) fun _ => some p) := dif_pos hb

theorem startAt_right (hD : D.Good k) (hx : D.At k x)
    (hp : c.world.Has p (.id .nat (numeral S k) b)) :
    ((D.fam c (.id c) b).res c.pr).Rt _ (.id _) (D.term (.id c) b) (D.startAt k x b p) := by
  have hb : IsNum c.world k b := ⟨p, hp⟩
  have := (glues hD hx hb).fam.right (some_path hb hp)
  rw [Stage.sub_pr, Exp.subst_var] at this
  rw [startAt_eq hb, Code.rt_res_id]; exact this

theorem startAt_start (hD : D.Good k) (hx : D.At k x)
    (hp : c.world.Has p (.id .nat (numeral S k) b)) :
    (D.startAt k x b p).res (c.side false) = D.val k x b := by
  have hb : IsNum c.world k b := ⟨p, hp⟩
  rw [startAt_eq hb, ← (glues hD hx hb).fam.nat (some_path hb hp), Code.resP_side, val, dif_pos hb,
    Stage.pr_side]
  rfl

theorem startAt_res (hD : D.Good k) (hx : D.At k x)
    (hp : c.world.Has p (.id .nat (numeral S k) b)) (σ : Map c' c) :
    (D.res σ).startAt k (x.res σ) (b.subst σ.sub) (p.subst σ.sub) =
      (D.startAt k x b p).res σ.sq := by
  have hb : IsNum c.world k b := ⟨p, hp⟩
  have G := glues hD hx hb
  rw [startAt_eq (hb.sub σ.map), startAt_eq hb, ← G.fam.nat (some_path hb hp) σ.sq, Stage.pr_comp]
  have e : resP (c' := c.sq) (bothChoice (noChoice c.corners) fun _ => some p) σ.sq =
      bothChoice (noChoice c'.corners) fun _ => some (p.subst σ.sub) := by
    funext ⟨i, j⟩; cases j <;> rfl
  have g := G.res σ (ρ := c'.pr) (P := bothChoice (noChoice _) fun _ => some (p.subst σ.sub)) (by
    have := (some_path hb hp).res σ.sq
    rwa [e, Stage.pr_comp] at this)
  rw [e]
  refine Eq.trans ?_ g
  rw [choiceVal_res hD hx, ← numChoice_res hb σ.map, ← hD.fam_res hb,
    show (D.term (.id c) b).subst σ.sub = D.term σ (b.subst σ.sub) from
      Spread.term_res (D := D.spread k) (ρ := .id c) b σ]
  rw [show (D.res σ).term (.id c') (b.subst σ.sub) = D.term σ (b.subst σ.sub) from
    (res_term (D := D) (σ := σ) (ρ := .id c')).trans (by rw [Map.comp_id])]
  exact congrArg (fun m => Code.glue (D.fam c' m (b.subst σ.sub)) ((numChoice hb).res σ.map)
    (D.term σ (b.subst σ.sub)) ((D.choiceVal k x hb).res σ) c'.sq c'.pr _) (Map.comp_id σ)

theorem refl_path (hN : S.Numbers) (Δ : World S X.rel) :
    Δ.Has (.refl (numeral S k)) (.id .nat (numeral S k) (numeral S k)) :=
  have h := Derivable.numeral hN Δ.ok k; .refl h.regular.2 h

theorem startLink_end (hD : D.Good k) (hx : D.At k x) :
    (D.startLink k x).res (c.side true) = (D.overLink k x).res (c.side false) := by
  have hr := refl_path (k := k) hD.num c.world
  have hb : IsNum c.world k (numeral S k) := ⟨_, hr⟩
  have G := glues hD hx hb
  obtain ⟨h, W, κ, H⟩ := IsOver.exists hD hx
  have hP : (numChoice hb).Full c (.id c) fun _ => some (.refl (numeral S k)) := fun _ =>
    ⟨_, rfl, by change World.Has _ _ (.id .nat _ ((numeral S k).subst _)); rwa [numeral_subst]⟩
  rw [startLink, startAt_eq hb, ← G.fam.nat (some_path hb hr), Code.resP_side, overLink_eq hD H,
    H.start]
  refine (G.full hP).trans ?_
  have h₁ := choiceVal_spec hD hb hP H
  rw [numeral_subst] at h₁
  have hp : (D.spread k).Path (.id c) (numeral S k) (.refl (numeral S k)) := spread_path.2 hr
  refine (h₁.unique hD.spread (.const hD.spread H.over hp)).trans ?_
  exact congrArg W.res (Spread.gen_eq h hp rfl rfl).symm

theorem overLink_res (hD : D.Good k) (hx : D.At k x) (σ : Map c' c) :
    (D.res σ).overLink k (x.res σ) = (D.overLink k x).res σ.sq := by
  obtain ⟨h, W, κ, H⟩ := IsOver.exists hD hx
  have key : ∀ {a : Tm S} (_ : (numeral S k).subst σ.sub = a), ∃ (h' : c'.world.Has a .nat)
      (m : Map (c'.path h') (c.path h)), m.sub = lift (lift σ.sub) ∧ m.fn = σ.fn := by
    rintro _ rfl; exact ⟨h.sub σ.map, Stage.over h σ, Stage.over_sub h σ, rfl⟩
  obtain ⟨h', m, hm, hm'⟩ := key (numeral_subst σ.sub k)
  rw [overLink_eq hD H, overLink_eq (hD.res σ) (H.res hD σ h' m hm hm')]

theorem fam_num (hD : D.Good k) {σ : Map c' c} : (D.res σ).fam c' (.id c') (numeral S k) =
    (D.fam c (.id c) (numeral S k)).res σ := by
  rw [← hD.fam_res (.numeral hD.num k), numeral_subst]
  exact congrArg (fun m => D.fam c' m _) (Map.comp_id σ)

theorem term_num {σ : Map c' c} : (D.res σ).term (.id c') (numeral S k) =
    (D.term (.id c) (numeral S k)).subst σ.sub := by
  rw [show (D.term (.id c) (numeral S k)).subst σ.sub = D.term σ ((numeral S k).subst σ.sub) from
    Spread.term_res (D := D.spread k) (ρ := .id c) _ σ, numeral_subst]
  exact (res_term (D := D) (σ := σ) (ρ := .id c')).trans (by rw [Map.comp_id])

theorem At.res (hD : D.Good k) (hx : D.At k x) (σ : Map c' c) : (D.res σ).At k (x.res σ) := by
  have := (hD.good (.numeral hD.num k)).res_right hx σ
  rw [At, fam_num hD, term_num]; exact this

variable (hD : D.Good k) (hx : D.At k x)
include hD hx

theorem overLink_right : ((D.fam c (.id c) (numeral S k)).res c.pr).Rt _ (.id _)
    (D.term (.id c) (numeral S k)) (D.overLink k x) := by
  obtain ⟨h, W, κ, H⟩ := IsOver.exists hD hx
  rw [overLink_eq hD H]; exact H.link_right

theorem overLink_end : (D.overLink k x).res (c.side true) = x := by
  obtain ⟨h, W, κ, H⟩ := IsOver.exists hD hx
  rw [overLink_eq hD H]; exact H.end

/-- The link is right. -/
theorem link_right : ((D.fam c (.id c) (numeral S k)).res c.pr).Rt _ (.id _)
    (D.term (.id c) (numeral S k)) (D.link k x) :=
  (hD.good (.numeral hD.num k)).link_right (startAt_right hD hx (refl_path hD.num _))
    (overLink_right hD hx) (startLink_end hD hx)

/-- It starts at the value of the term at the numeral. -/
theorem link_start : (D.link k x).res (c.side false) = D.val k x (numeral S k) :=
  ((hD.good (.numeral hD.num k)).link_start (startAt_right hD hx (refl_path hD.num _))
    (overLink_right hD hx) (startLink_end hD hx)).trans (startAt_start hD hx (refl_path hD.num _))

/-- It ends at the given value. -/
theorem link_end : (D.link k x).res (c.side true) = x :=
  ((hD.good (.numeral hD.num k)).link_end (startAt_right hD hx (refl_path hD.num _))
    (overLink_right hD hx) (startLink_end hD hx)).trans (overLink_end hD hx)

/-- It commutes with restriction. -/
theorem link_res (σ : Map c' c) : (D.res σ).link k (x.res σ) = (D.link k x).res σ.sq := by
  have h := (hD.good (.numeral hD.num k)).link_res (startAt_right hD hx (refl_path hD.num _))
    (overLink_right hD hx) (startLink_end hD hx) σ
  refine Eq.trans ?_ h
  have e := startAt_res hD hx (refl_path hD.num _) σ
  rw [Exp.subst, numeral_subst] at e
  rw [link, startLink, e, overLink_res hD hx, fam_num hD, term_num]

end Link

end NumFam

end ComputationalPaths.DependentPath
