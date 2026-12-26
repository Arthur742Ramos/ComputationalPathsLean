/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.AreasMap
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.CoreTerms
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Soundness

/-!
# Interpretations with given holonomies and areas

* `exists_square`: two loops with the same holonomy are the sides of a square of any given area.
* `Dat`: holonomies for the edges and four twists.  `Dat.J D num S` is the interpretation in
  which the relation from `p` to `q` is a square of area `num p q`.
* `Dat.good`: it satisfies all rules if related paths have the same holonomy, and if a twist is
  zero whenever the calculus has the rule for that step.
* `Ev.changed`: the terms of `CoreTerms.lean` have the same value for all twists.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open BsComp (cn)
open TypedPath
section

variable {K L M N : St}
variable {H A : Type v} [Group H] [AddCommGroup A] [DistribMulAction H A]

/-- The point of the base that a function to the group and a function on pairs give. -/
def Bs.of {K : Type} (l : K → H) (β : K → K → A) : Bs H A K where
  g := fun x y => (l x)⁻¹ * l y
  c := fun x y z => (l x)⁻¹ • (β y z - β x z + β x y)
  gg := fun x y z => by group
  cc := fun x y z w => by
    rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one, ← smul_sub, ← smul_add, ← smul_sub]
    refine (congrArg _ ?_).trans (smul_zero _); abel

/-- One, and `h` at the end. -/
def ld {K : St} (h : H) (x : St.dbl K) : H := if x.2 then h else 1

/-- The path with a given holonomy. -/
def Bs.seg {K : St} (h : H) : Bs H A (St.dbl K) := Bs.of (ld h) fun _ _ => 0

theorem Bs.g_inv {K : Type} (b : Bs H A K) (x y : K) : b.g x y = (b.g y x)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((b.gg x y x).trans (b.g_self x))

/-- The holonomy of a path. -/
def Bs.hl (b : Bs H A I₁) : H := b.g (cn BsComp.oo false) (cn BsComp.oo true)

/-- The numbers of a path. -/
def Bs.nb (b : Bs H A I₁) (i j : Bool) : A :=
  b.c (cn BsComp.oo false) (cn BsComp.oo i) (cn BsComp.oo j)

theorem Bs.eq_of (b : Bs H A I₁) (_ : ∀ e, b.res (side e id) = Bs.pt) :
    b = Bs.of (ld b.hl) (fun x y => b.nb x.2 y.2) := by
  have g₀ : ∀ x : I₁, b.g (cn BsComp.oo false) x = ld b.hl x := by
    rintro ⟨⟨⟩, _ | _⟩
    · exact b.g_self _
    · rfl
  refine Bs.ext ?_ ?_
  · funext x y
    change _ = (_)⁻¹ * _
    rw [← g₀, ← g₀, ← b.g_inv, b.gg]
  · funext x y z
    change _ = (_)⁻¹ • _
    rw [← g₀]
    refine eq_inv_smul_iff.2 (sub_eq_zero.1 ?_)
    refine Eq.trans ?_ (b.cc (cn BsComp.oo false) x y z)
    simp only [Bs.nb]; abel

theorem Bs.nb_ff (b : Bs H A I₁) (h : ∀ e, b.res (side e id) = Bs.pt) : b.nb false false = 0 :=
  pt_c (h false) (() : Unit) () ()
theorem Bs.nb_ft (b : Bs H A I₁) (h : ∀ e, b.res (side e id) = Bs.pt) : b.nb false true = 0 :=
  (b.c_left _ _).trans (pt_c (h false) (() : Unit) () ())
theorem Bs.nb_tt (b : Bs H A I₁) (h : ∀ e, b.res (side e id) = Bs.pt) : b.nb true true = 0 :=
  (b.c_right _ _).trans ((congrArg _ (pt_c (h true) (() : Unit) () ())).trans (smul_zero _))

/-- The numbers of the square. -/
def fnb (p q : Bs H A I₁) (m : A) (x y : St.dbl I₁) : A :=
  if x.1.2 = y.1.2 then
    (if x.1.2 then q.nb x.2 y.2 + (zz y.2 - zz x.2) • m else p.nb x.2 y.2) else 0

/-- **A square with a given boundary and area.** -/
theorem exists_square (p q : Bs H A I₁) (hp : ∀ e, p.res (side e id) = Bs.pt)
    (hq : ∀ e, q.res (side e id) = Bs.pt) (h : p.hl = q.hl) (m : A) :
    ∃ b : Bs H A (St.dbl I₁), b.res (up (side false id)) = p ∧ b.res (up (side true id)) = q ∧
      (∀ e, b.res (side e id) = Bs.pt) ∧ b.ar = m := by
  refine ⟨.of (ld p.hl) (fnb p q m), ?_, ?_, fun e => ?_, ?_⟩
  · refine Eq.trans ?_ (p.eq_of hp).symm
    refine Bs.ext rfl ?_
    funext x y z
    simp [Bs.of, fnb, up, side, ld]
  · refine Eq.trans ?_ (q.eq_of hq).symm
    refine Bs.ext (by rw [← h]; rfl) ?_
    funext x y z
    simp only [Bs.of, fnb, up, side, ← h, if_true]
    refine congrArg _ ?_
    simp only [sub_smul]; abel
  · refine Bs.ext ?_ ?_
    · funext x y; exact inv_mul_cancel _
    · funext x y z
      have k : ∀ x y : I₁, fnb p q m (cn x e) (cn y e) = 0 := fun x y => by
        have k₀ : p.nb e e = 0 := by cases e; exacts [p.nb_ff hp, p.nb_tt hp]
        have k₁ : q.nb e e = 0 := by cases e; exacts [q.nb_ff hq, q.nb_tt hq]
        simp [fnb, k₀, k₁]
      change (ld p.hl (cn x e))⁻¹ • (fnb p q m (cn y e) (cn z e) - fnb p q m (cn x e) (cn z e) +
        fnb p q m (cn x e) (cn y e)) = 0
      rw [k, k, k]; simp
  · simp [Bs.ar, Bs.prism, Bs.of, ld, fnb, q₂, p.nb_ft hp, q.nb_ft hq, zz]

/-- The twist changes the area. -/
theorem Bs.ar_tw (a : A) (ha : ∀ h : H, h • a = a) (b : Bs H A (St.dbl I₁)) :
    (b.tw a ha (fun y => y.1.2) fun y => y.2).ar = b.ar + a := by
  simp [Bs.ar, Bs.prism, Bs.tw, q₂, zz]; abel

/-- Holonomies for the edges, areas for the relations, and five twists. -/
structure Dat (G : Graph.{u}) (H A : Type v) [Group H] [AddCommGroup A] [DistribMulAction H A] where
  ho : {a b : G.Vertex} → G.Edge a b → H
  aP : A
  aF : A
  aC : A
  aV : A
  aE : A
  hP : ∀ h : H, h • aP = aP
  hF : ∀ h : H, h • aF = aF
  hC : ∀ h : H, h • aC = aC
  hV : ∀ h : H, h • aV = aV
  hE : ∀ h : H, h • aE = aE

/-- The twist of the base. -/
def twB (a : A) (ha : ∀ h : H, h • a = a) : Tw (Bsf H A) where
  op := fun r s b => Bs.tw a ha r s b
  res := fun {_ _} _ {_} _ _ _ => rfl
  left := fun r s b h => Bs.tw_left a ha r s b h
  right := fun r s b h => Bs.tw_right a ha r s b h

theorem twB_zero (a : A) (ha : ∀ h : H, h • a = a) (h : a = 0) : twB a ha = Tw.one _ := by
  subst h
  have : (fun {L : St} {x : L → St.one} (r s : L → Bool) (b : (Bsf H A).fam x) =>
      (Bs.tw (0 : A) ha r s b : (Bsf H A).fam x)) = fun {L} {x} r s b => b := by
    funext L x r s b; exact Bs.ext rfl (by funext x y z; simp [Bs.tw])
  unfold twB Tw.one
  congr

theorem twB_congr {a b : A} (h : a = b) (ha : ∀ h : H, h • a = a) (hb : ∀ h : H, h • b = b) :
    twB a ha = twB b hb := by subst h; rfl

variable {G : Graph.{u}} {S : Families.{u} G}

/-- The interpretation. -/
noncomputable def Dat.I (D : Dat G H A)
    (rel : {a b : G.Vertex} → BasePath G a b → BasePath G a b → Bs H A (St.dbl I₁)) :
    Interp.{u, v} G where
  B := Bsf H A
  vtx := fun _ => (Bs.pt : Bs H A St.one)
  edge := fun e => (Bs.seg (K := St.one) (D.ho e) : Bs H A I₁)
  edge0 := fun e => Bs.ext (by funext x y; simp [Bs.seg, Bs.of, side, Bsf, Bs.res, ld])
    (by funext x y z; simp [Bs.seg, Bs.of, side, Bsf, Bs.res, ld])
  edge1 := fun e => Bs.ext (by funext x y; simp [Bs.seg, Bs.of, side, Bsf, Bs.res, ld])
    (by funext x y z; simp [Bs.seg, Bs.of, side, Bsf, Bs.res, ld])
  rel := fun p q => rel p q
  tP := twB D.aP D.hP
  tF := twB D.aF D.hF
  tC := twB D.aC D.hC
  tV := twB D.aV D.hV
  tE := twB D.aE D.hE

end

variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G}

/-! ## The interpretation in the base with holonomies and areas -/

/-- The same interpretation with other relations and twists. -/
@[reducible] def Interp.changed (I : Interp.{u, v} G)
    (rel : {a b : G.Vertex} → (p q : BasePath G a b) → I.B.fam
    (_root_.id ∘ (pr : St.dbl St.one → St.one) ∘ pr)) (tP tF tC tV tE : Tw I.B) :
    Interp.{u, v} G :=
  { I with rel := rel, tP := tP, tF := tF, tC := tC, tV := tV, tE := tE }

/-- **Terms without the steps that can be twisted do not see the twists.** -/
theorem Ev.changed {I : Interp.{u, v} G} {c₀ : Prop}
    {rel : {a b : G.Vertex} → (p q : BasePath G a b) → I.B.fam
    (_root_.id ∘ (pr : St.dbl St.one → St.one) ∘ pr)} {tP tF tC tV tE : Tw I.B}
    (hr : c₀ → ∀ {a b : G.Vertex} (p q : BasePath G a b), rel p q = I.rel p q)
    {k : Kind} {ρ : Env.{v + 1} K} {t : Exp S k} {x : Val K k} (h : Ev I ρ t x) :
    t.Core c₀ → Ev (I.changed rel tP tF tC tV tE) ρ t x := by
  induction h with
  | base => exact fun _ => .base (I := I.changed rel tP tF tC tV tE)
  | sig _ _ iA iB => exact fun c => .sig (iA c.1) fun f u => iB f u c.2
  | id _ _ _ iA ia ib => exact fun c => .id (iA c.1) (ia c.2.1) (ib c.2.2)
  | var => exact fun _ => .var
  | vertex => exact fun _ => .vertex (I := I.changed rel tP tF tC tV tE)
  | edge => exact fun _ => .edge (I := I.changed rel tP tF tC tV tE)
  | rel c _ _ e i j =>
    exact fun k => .rel (I := I.changed rel tP tF tC tV tE) c (i (core_quote _)) (j (core_quote _))
      (e.trans (congrArg (fun a => ULift.up (I.B.res (up (up (Interp.bang _))) a)) (hr k _ _).symm))
  | refl _ i => exact fun c => .refl (i c)
  | pair _ _ _ ia iB ib => exact fun c => .pair (ia c.2.1) (fun f u => iB f u c.1) (ib c.2.2)
  | fst _ i => exact fun c => .fst (i c)
  | snd _ i => exact fun c => .snd (i c)
  | J _ _ _ ip iC id => exact fun c => .J (ip c.2.2.2.2) (iC c.1) (id c.2.2.1)
  | fstBeta _ i => exact fun c => .fstBeta (i c.2.1)
  | sndBeta _ i => exact fun c => .sndBeta (i c.2.2)
  | jBeta _ i => exact fun c => .jBeta (i c.2.2)
  | _ => exact fun c => c.elim

/-- Closed terms have one value in all environments. -/
theorem ev_closed {I : Interp.{u, v} G} {k : Kind} {t : Exp S k} (ht : ∀ r, t.ren r = t)
    {ρ ρ' : Env.{v + 1} K} {x y : Val K k} (h : Ev I ρ t x) (h' : Ev I ρ' t y) : x = y := by
  let τ : Env.{v + 1} K := fun i => if i % 2 = 0 then ρ (i / 2) else ρ' (i / 2)
  have h₁ : Ev I τ (t.ren fun i => 2 * i) x := Ev.ren _ (Ev.env h (by
    funext i; simp only [τ]
    rw [if_pos (by omega), show 2 * i / 2 = i by omega]))
  have h₂ : Ev I τ (t.ren fun i => 2 * i + 1) y := Ev.ren _ (Ev.env h' (by
    funext i; simp only [τ]
    rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]))
  rw [ht] at h₁ h₂
  exact Ev.uniq h₁ h₂

section
variable {H A : Type v} [Group H] [AddCommGroup A] [DistribMulAction H A] (D : Dat G H A)

/-- An environment. -/
def ev₀ (K : St) : Env.{v + 1} K := fun _ => ⟨T.unit K, star K⟩

/-- The same data without twists. -/
def Dat.flat (D : Dat G H A) : Dat G H A where
  ho := D.ho
  aP := 0
  aF := 0
  aC := 0
  aV := 0
  aE := 0
  hP := smul_zero
  hF := smul_zero
  hC := smul_zero
  hV := smul_zero
  hE := smul_zero

theorem exists_qv (S : Families.{u} G) {a b : G.Vertex} (p : BasePath G a b) :
    ∃ q : Sec (LT H A St.one).fm.toPre, ∀ (D' : Dat G H A) (_ : @D'.ho = @D.ho)
    (rel : {a b : G.Vertex} → BasePath G a b → BasePath G a b →
      Bs H A (St.dbl I₁)) {K : St} (ρ : Env.{v + 1} K),
      EvM (D'.I rel) ρ (quote S p) ⟨LT H A K, q.sub (Interp.bang K)⟩ := by
  obtain ⟨q, hq⟩ := ev_quote (I := D.flat.I fun _ _ => Bs.pt) (S := S) (ev₀ St.one) p
  refine ⟨q, fun D' hD rel K ρ => ?_⟩
  obtain ⟨q', hq'⟩ := ev_quote (I := D.flat.I fun _ _ => Bs.pt) (S := S) ρ p
  have e := ev_closed (k := .tm) (quote_ren p) hq' (Ev.sub (k := .tm) hq (Interp.bang K))
  rcases D with ⟨ho, a₁, a₂, a₃, a₄, a₅, h₁, h₂, h₃, h₄, h₅⟩
  rcases D' with ⟨ho', b₁, b₂, b₃, b₄, b₅, k₁, k₂, k₃, k₄, k₅⟩
  cases hD
  exact Ev.changed (k := .tm) (I :=
      Dat.I (Dat.flat ⟨ho, a₁, a₂, a₃, a₄, a₅, h₁, h₂, h₃, h₄, h₅⟩) fun _ _ => Bs.pt)
      (c₀ := False) (rel := fun p q => rel p q)
    False.elim (EvM.cast hq' e) (core_quote p)

/-- The value of a base path. -/
noncomputable def Dat.qv (S : Families.{u} G) {a b : G.Vertex} (p : BasePath G a b) :
    Sec (LT H A St.one).fm.toPre := (exists_qv D.flat S p).choose

open Classical in
/-- The square of a relation. -/
noncomputable def Dat.cell (S : Families.{u} G)
    (num : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A) {a b : G.Vertex}
    (p q : BasePath G a b) : Bs H A (St.dbl I₁) :=
  if h : ∃ b : Bs H A (St.dbl I₁), b.res (up (side false id)) = lp (D.qv S p) ∧
      b.res (up (side true id)) = lp (D.qv S q) ∧ (∀ e, b.res (side e id) = Bs.pt) ∧
      b.ar = num p q then h.choose else Bs.pt

variable (num : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A)

theorem Dat.cell_ok {a b : G.Vertex} {p q : BasePath G a b}
    (h : (lp (D.qv S p)).hl = (lp (D.qv S q)).hl) :
    (D.cell S num p q).res (up (side false id)) = lp (D.qv S p) ∧
      (D.cell S num p q).res (up (side true id)) = lp (D.qv S q) ∧
      (∀ e, (D.cell S num p q).res (side e id) = Bs.pt) ∧ (D.cell S num p q).ar = num p q := by
  have e := exists_square _ _ (lp_side (D.qv S p)) (lp_side (D.qv S q)) h (num p q)
  rw [cell, dif_pos e]
  exact e.choose_spec

/-- The interpretation with given areas of the relations. -/
noncomputable abbrev Dat.J (S : Families.{u} G) : Interp.{u, v} G := D.I (D.cell S num)

theorem Dat.ev_qv {a b : G.Vertex} (p : BasePath G a b) (ρ : Env.{v + 1} K) :
    EvM (D.J num S) ρ (quote S p) ⟨LT H A K, (D.qv S p).sub (Interp.bang K)⟩ :=
  (exists_qv D.flat S p).choose_spec D rfl _ ρ

theorem Dat.good {R : Relations G}
    (hR : ∀ {a b : G.Vertex} {p q : BasePath G a b}, R a b p q →
      (lp (D.qv S p)).hl = (lp (D.qv S q)).hl)
    (hP : S.Triangle → D.aP = 0) (hF : S.ExtBeta ∨ S.ExtRefl → D.aF = 0)
    (hC : S.CodeTriangle → D.aC = 0) (hE : S.ExtTriangle → D.aE = D.aV)
    (hV : S.ExtReflTriangle → D.aV = 0) :
    (D.J num S).Good S R where
  rel := by
    intro a b p q r K ρ p' q' hp hq
    cases Dv.inj (Ev.uniq (k := .tm) hp (D.ev_qv num p ρ))
    cases Dv.inj (Ev.uniq (k := .tm) hq (D.ev_qv num q ρ))
    obtain ⟨h₀, h₁, hs, -⟩ := D.cell_ok (num := num) (hR r)
    let x : ((LT H A St.one).path (D.qv S p) (D.qv S q)).fm.fam id :=
      ⟨⟨⟨D.cell S num p q⟩, congrArg ULift.up (hs false), congrArg ULift.up (hs true)⟩,
        Subtype.ext (congrArg ULift.up h₀), Subtype.ext (congrArg ULift.up h₁)⟩
    exact ⟨(((LT H A St.one).path (D.qv S p) (D.qv S q)).fm.sec (f := id) x).sub
        (Interp.bang K), rfl⟩
  tP := fun h => twB_zero _ _ (hP h)
  tF := fun h => twB_zero _ _ (hF h)
  tC := fun h => twB_zero _ _ (hC h)
  tE := fun h => twB_congr (hE h) _ _
  tV := fun h => twB_zero _ _ (hV h)

/-- The value of a relation has the given area. -/
theorem Dat.ar_rel {a b : G.Vertex} {p q : BasePath G a b}
    (h : (lp (D.qv S p)).hl = (lp (D.qv S q)).hl) {ρ : Env.{v + 1} St.one}
    {e f : Sec (LT H A St.one).fm.toPre} {x : Sec ((LT H A St.one).path e f).fm.toPre}
    (hx : EvM (D.J num S) ρ (Exp.rel (S := S) p q) ⟨_, x⟩) : (sq x).ar = num p q := by
  rw [← (D.cell_ok (num := num) h).2.2.2]
  generalize hv : (⟨_, x⟩ : Dv.{v + 1} St.one) = v at hx
  unfold EvM at hx
  cases hx with | @rel _ _ _ _ _ _ p' q' c h₁ h₂ e =>
  have k : sq x = sq (e := p') (f := q') c := sq_congr (e' := p') (f' := q') (q := c) hv
  rw [k]
  exact congrArg (fun a => Bs.ar (dn a)) e
end

end ComputationalPaths.DependentPath.Corner
