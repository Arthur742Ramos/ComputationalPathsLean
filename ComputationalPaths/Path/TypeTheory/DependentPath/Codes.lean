/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.LoopsAtNumerals
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRelations

/-!
# Codes of types

Every type has a code at every stage, and the code says which values are right for a term.

* A value of a point of the base is data of it at all corners, in all later worlds (`Spots`).
* A value of a pair is a pair of values, and a point of a family has no data.
* A value of a path `q` from `a` to `b` is a value of `b` with twice as many corners.  It goes
  from the value of `a`, moved along `q`, to the value of `b`.  This one definition covers paths,
  paths between paths and so on.
* A value of a function sends the right values of the arguments to right values of the results, at
  all later stages, and it says nothing about other arguments.
* A value of a point of the universe is a set for each corner, with bijections.  The code of the
  type of its elements contains this value.

The type of a term is not always a part of the term, but to move a value one has to know its type.
So the types get codes, which are data too.

* `Code c`, `Code.res`: the codes of types at a stage, and their restriction.
* `Code.rel`: what a code says about values.  `Code.Rt T ρ t x`: `x` is a right value of the term
  `t`, for the restriction of `T` along `ρ`.
* `Code.Good`: the parts of the code fit together.
* `Code.Good.stable`: right values and lifts are stable under restriction.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-- The shape of the values of a type. -/
def Exp.valShape : {k : Kind} → Exp S k → ValShape
  | _, .base => .dots
  | _, .sig A B => .pair A.valShape B.valShape
  | _, .pi A B => .fn A.valShape B.valShape
  | _, .id A _ _ => .path A.valShape
  | _, .univ => .uni
  | _, .el _ => .elt
  | _, .nat => .num
  | _, _ => .star

theorem Exp.valShape_subst {k : Kind} (t : Exp S k) : ∀ σ : Nat → Tm S,
    (t.subst σ).valShape = t.valShape := by
  induction t <;> intro σ <;> simp_all only [Exp.subst, Exp.valShape]

/-- `x` is a right value of the function `f` of the type `T`. -/
structure IsFn (P : Rel c) (B : Fam c) (T : Ty S) (s t : ValShape) (f : Tm S) (x : Value c) :
    Prop where
  /-- The function is typed. -/
  has : c.world.Has f T
  /-- The shape. -/
  shape : x.shape = .fn s t
  /-- There is a right value for every right argument. -/
  «exists» : ∀ {c' : Stage S} {ρ : Map c' c} {a : Tm S} {v : Value c'}, P.rt c' ρ a v →
    ∃ w, x.App c' ρ a v w ∧ (B c' ρ a v).rt c' (.id c') (.app (f.subst ρ.sub) a) w
  /-- There is no value for other arguments. -/
  arg : ∀ {c' : Stage S} {ρ : Map c' c} {a : Tm S} {v w : Value c'}, x.App c' ρ a v w → P.rt c' ρ a
    v
  /-- The value is unique. -/
  unique : ∀ {c' : Stage S} {ρ : Map c' c} {a : Tm S} {v w w' : Value c'}, x.App c' ρ a v w →
    x.App c' ρ a v w' → w = w'
  /-- The value commutes with restriction. -/
  res : ∀ {c' c'' : Stage S} {ρ : Map c' c} {a : Tm S} {v w : Value c'}, x.App c' ρ a v w →
    ∀ τ : Map c'' c', x.App c'' (ρ.comp τ) (a.subst τ.sub) (v.res τ) (w.res τ)

/-- The codes of types at a stage. -/
inductive Code : Stage S → Type (max (u + 1) 2)
  /-- The code of the base. -/
  | base {c : Stage S} : Code c
  /-- The code of a family at a point. -/
  | fam {c : Stage S} (F : S.Sym) (a : Tm S) : Code c
  /-- The code of a type of pairs.  The code of the second component depends on the first
  component and its value, at all stages over `c`.  Its type is `B₀`, with one more variable. -/
  | sig {c : Stage S} (A : Code c) (B₀ : Ty S)
      (B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c') : Code c
  /-- The code of a type of functions.  The code of the result depends on the argument. -/
  | pi {c : Stage S} (A : Code c) (B₀ : Ty S)
      (B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c') : Code c
  /-- The code of the paths from `a` to `b`, which have the values `x` and `y`. -/
  | id {c : Stage S} (A : Code c) (a b : Tm S) (x y : Value c) : Code c
  /-- The code of the universe. -/
  | univ {c : Stage S} : Code c
  /-- The code of the elements of a point of the universe with the value `C`. -/
  | el {c : Stage S} (C : SetsAt c) : Code c
  /-- The code of the natural numbers. -/
  | nat {c : Stage S} : Code c

namespace Code

/-- The type of a code. -/
def ty : {c : Stage S} → Code c → Ty S
  | _, base => .base
  | _, fam F a => .fam F a
  | _, sig A B₀ _ => .sig A.ty B₀
  | _, pi A B₀ _ => .pi A.ty B₀
  | _, id A a b _ _ => .id A.ty a b
  | _, univ => .univ
  | _, el C => .el C.pt.1
  | _, nat => .nat

/-- Restriction of codes. -/
noncomputable def res : {c : Stage S} → Code c → {c' : Stage S} → Map c' c → Code c'
  | _, base, _, _ => base
  | _, fam F a, _, ρ => fam F (a.subst ρ.sub)
  | _, sig A B₀ B, _, ρ => sig (A.res ρ) (B₀.subst (lift ρ.sub)) fun c'' τ => B c'' (ρ.comp τ)
  | _, pi A B₀ B, _, ρ => pi (A.res ρ) (B₀.subst (lift ρ.sub)) fun c'' τ => B c'' (ρ.comp τ)
  | _, id A a b x y, _, ρ => id (A.res ρ) (a.subst ρ.sub) (b.subst ρ.sub) (x.res ρ) (y.res ρ)
  | _, univ, _, _ => univ
  | _, el C, _, ρ => el ((C.res ρ.map).along ρ.fn)
  | _, nat, _, _ => nat

/-- What a code says about values.  A lift of a pair lifts the first component, extends the second
component by constant data to the end of this lift, and lifts it from there. -/
def rel : {c : Stage S} → Code c → Rel c
  | _, base =>
      { rt := fun c' _ t x => ∃ D : Spots c'.world c'.corners, x = .dots D ∧ D.pt.1 = t
        std := fun _ _ _ _ _ h hp _ u x Y κ => ∃ D Y' κ', x = .dots D ∧ Y = .dots Y' ∧ κ = .dots
          κ' ∧
          Corners.StdLift h hp u D Y' κ' }
  | _, fam F a =>
      { rt := fun c' ρ t x => c'.world.Has t (.fam F (a.subst ρ.sub)) ∧ x = .star
        std := fun _ _ _ _ _ _ _ _ _ _ _ _ => True }
  | _, sig A B₀ B =>
      { rt := fun c' ρ t x => c'.world.Has t (.sig (A.ty.subst ρ.sub) (B₀.subst (lift ρ.sub))) ∧
          ∃ y z, x = .pair y z ∧ A.rel.rt c' ρ (.fst t) y ∧
            (B c' ρ (.fst t) y).rel.rt c' (.id c') (.snd t) z
        std := fun c' _ _ b p h hp ρ u x Y κ => ∃ x₁ x₂ Y₁ Y₂ κ₁ κ₂ e l, x = .pair x₁ x₂ ∧
          Y = .pair Y₁ Y₂ ∧ κ = .pair κ₁ κ₂ ∧
          A.rel.rt _ ρ (.fst u) Y₁ ∧
          A.rel.rt _ (ρ.comp ((c'.at h hp).comp c'.pr)) (.fst (u.subst (inst₂ b p))) κ₁ ∧
          A.rel.std c' h hp ρ (.fst u) x₁ Y₁ κ₁ ∧
          (B c'.sq (ρ.comp ((c'.at h hp).comp c'.pr)) (.fst (u.subst (inst₂ b p))) κ₁).rel.rt _
            (.id _) (.snd (u.subst (inst₂ b p))) e ∧ e.res (c'.side true) = x₂ ∧ e.Flat ∧
          Rel.Lift h hp (B _ ρ (.fst u) Y₁).rel ((B _ ρ (.fst u) Y₁).rel.atEnd hp) (.snd u)
            (e.res (c'.side false)) Y₂ l ∧
          ((B c'.sq (ρ.comp ((c'.at h hp).comp c'.pr)) (.fst (u.subst (inst₂ b p))) κ₁).rel.res
            (c'.bits₃ false false true)).Comp (.snd (u.subst (inst₂ b p))) l e κ₂ }
  | _, pi A B₀ B =>
      { rt := fun _ ρ t x => IsFn (A.rel.res ρ) (fun c'' τ a v => (B c'' (ρ.comp τ) a v).rel)
          (.pi (A.ty.subst ρ.sub) (B₀.subst (lift ρ.sub))) A.ty.valShape B₀.valShape t x
        std := fun _ _ _ b p h hp ρ u x Y κ =>
          Y = .fn A.ty.valShape B₀.valShape
            (Lifted A.rel (fun c'' τ a v => (B c'' τ a v).rel) A.ty b p u h ρ x) ∧
          κ = .fn A.ty.valShape B₀.valShape
            (Linked A.rel (fun c'' τ a v => (B c'' τ a v).rel) A.ty u h hp ρ x) }
  | _, id A a b x y =>
      { rt := fun c' ρ q z =>
          c'.world.Has q (.id (A.ty.subst ρ.sub) (a.subst ρ.sub) (b.subst ρ.sub)) ∧
          ∃ z', z = .path z' ∧ A.rel.rt c'.sq (ρ.comp c'.pr) (b.subst ρ.sub) z' ∧
            z'.res (c'.side true) = y.res ρ ∧ (A.rel.res ρ).Mv (A.ty.subst ρ.sub) (a.subst ρ.sub)
              (b.subst ρ.sub) q (x.res ρ) (z'.res (c'.side false))
        std := fun _ _ _ _ _ _ _ _ _ _ _ _ => True }
  | _, univ =>
      { rt := fun c' _ t x => ∃ C : SetsAt c', x = .uni C ∧ C.pt.1 = t
        std := fun _ _ _ _ _ h hp _ u x Y κ => ∃ C Y' κ', x = .uni C ∧ Y = .uni Y' ∧ κ = .uni
          κ' ∧ Corners.StdLift h hp u C Y' κ' }
  | _, el C =>
      { rt := fun _ ρ t x => ∃ y, x = .elt y ∧ IsElt C ρ.map ρ.fn t y
        std := fun _ _ _ _ _ _ _ _ _ _ _ _ => True }
  | _, nat =>
      { rt := fun c' _ t x => ∃ n, x = .num n ∧ ∃ p, c'.world.Has p (.id .nat (numeral S n) t)
        std := fun _ _ _ _ _ _ _ _ _ _ _ _ => True }

/-- `x` is a right value of the term `t`, for the restriction of the code along `ρ`. -/
def Rt (T : Code c) (c' : Stage S) (ρ : Map c' c) (t : Tm S) (x : Value c') : Prop :=
  T.rel.rt c' ρ t x

/-- The value `y` of `b` is the value `x` of `a`, moved along the path `q`. -/
def Mv (T : Code c) (a b q : Tm S) (x y : Value c) : Prop := T.rel.Mv T.ty a b q x y

/-- The parts of a code fit together: the code of the second component commutes with restriction,
and the ends of a path have right values. -/
def Good : {c : Stage S} → Code c → Prop
  | _, base => True
  | _, fam _ _ => True
  | c, sig A B₀ B | c, pi A B₀ B => A.Good ∧ ∀ (c' : Stage S) (ρ : Map c' c) (t : Tm S)
    (x : Value c'),
      A.Rt c' ρ t x → (B c' ρ t x).Good ∧ (B c' ρ t x).ty = B₀.subst (cons t ρ.sub) ∧
        ∀ (c'' : Stage S) (τ : Map c'' c'),
          B c'' (ρ.comp τ) (t.subst τ.sub) (x.res τ) = (B c' ρ t x).res τ
  | c, id A a b x y => A.Good ∧ A.Rt c (.id c) a x ∧ A.Rt c (.id c) b y
  | _, univ => True
  | _, el _ => True
  | _, nat => True

theorem ty_res (T : Code c) : ∀ {c' : Stage S} (ρ : Map c' c), (T.res ρ).ty = T.ty.subst ρ.sub := by
  induction T with
  | base => intros; rfl
  | fam => intros; rfl
  | sig A B₀ B ih => intro c' ρ; exact congrArg (Exp.sig · _) (ih ρ)
  | pi A B₀ B ih => intro c' ρ; exact congrArg (Exp.pi · _) (ih ρ)
  | id A a b x y ih => intro c' ρ; exact congrArg (Exp.id · _ _) (ih ρ)
  | univ => intros; rfl
  | el C => intros; rfl
  | nat => intros; rfl

theorem res_id (T : Code c) : T.res (.id c) = T := by
  have hl : lift (S := S) .var = .var := by funext i; cases i <;> rfl
  induction T with
  | base => rfl
  | fam F a => exact congrArg _ (Exp.subst_var _)
  | sig A B₀ B ih =>
      simp only [res, ih]
      exact congrArg (fun B' => sig A B' B) ((congrArg B₀.subst hl).trans (Exp.subst_var _))
  | pi A B₀ B ih =>
      simp only [res, ih]
      exact congrArg (fun B' => pi A B' B) ((congrArg B₀.subst hl).trans (Exp.subst_var _))
  | id A a b x y ih => simp only [res, ih, Map.subst_id, Value.res_id]
  | univ => rfl
  | el C => exact congrArg el (Corners.res_id C)
  | nat => rfl

theorem res_res (T : Code c) : ∀ {c' c'' : Stage S} (ρ : Map c' c) (τ : Map c'' c'),
    (T.res ρ).res τ = T.res (ρ.comp τ) := by
  induction T with
  | base => intros; rfl
  | fam F a => intro c' c'' ρ τ; exact congrArg _ (Map.subst_comp _ _ _).symm
  | sig A B₀ B ih | pi A B₀ B ih =>
      intro c' c'' ρ τ
      simp only [res, ih, Exp.subst_subst, Exp.lift_subst]
      congr 1
      funext c₁ υ; rw [Map.assoc]
  | id A a b x y ih =>
      intro c' c'' ρ τ; simp only [res, ih, Map.subst_comp, Value.res_res]
  | univ => intros; rfl
  | el C =>
      intro c' c'' ρ τ
      exact congrArg (fun C => el (Corners.along (ρ.fn ∘ τ.fn) C)) (Corners.res_res ρ.map τ.map C)
  | nat => intros; rfl

/-- **What a restricted code says about values.** -/
theorem rel_res (T : Code c) : ∀ {c' : Stage S} (ρ : Map c' c), (T.res ρ).rel = T.rel.res ρ := by
  induction T with
  | base => intros; rfl
  | fam F a =>
      intro c' ρ
      refine Rel.ext ?_ rfl
      funext c'' τ t x; simp only [res, rel, Rel.res, Map.subst_comp]
  | sig A B₀ B ih =>
      intro c' ρ
      refine Rel.ext ?_ ?_
      · funext c'' τ t x
        simp only [res, rel, ih, ty_res, Rel.res, Map.subst_comp, Exp.subst_subst B₀,
          Exp.lift_subst]
        rfl
      · funext c'' _ _ b p h hp τ u x Y κ
        simp only [res, rel, ih, Rel.res, Map.assoc]
  | pi A B₀ B ih =>
      intro c' ρ
      refine Rel.ext ?_ ?_
      · funext c'' τ t x
        simp only [res, rel, ih, ty_res, Rel.res_res, Exp.valShape_subst]
        simp only [Rel.res, Map.subst_comp, Exp.subst_subst B₀, Exp.lift_subst, Map.assoc]
        rfl
      · funext c'' _ _ b p h hp τ u x Y κ
        simp only [res, rel, ih, ty_res, Rel.res, Exp.valShape_subst]
        have e₁ : Lifted (A.rel.res ρ) (fun c'' τ a v => (B c'' (ρ.comp τ) a v).rel)
            (A.ty.subst ρ.sub) b p u h τ x =
              Lifted A.rel (fun c'' τ a v => (B c'' τ a v).rel) A.ty b p u h (ρ.comp τ) x := by
          funext c₃ υ t v w
          exact propext (lifted_base A.rel (fun c'' τ a v => (B c'' τ a v).rel) A.ty u ρ τ x t v w
            b p υ)
        have e₂ : Linked (A.rel.res ρ) (fun c'' τ a v => (B c'' (ρ.comp τ) a v).rel)
            (A.ty.subst ρ.sub) u h hp τ x =
              Linked A.rel (fun c'' τ a v => (B c'' τ a v).rel) A.ty u h hp (ρ.comp τ) x := by
          funext c₃ υ t v w
          exact propext (linked_base A.rel (fun c'' τ a v => (B c'' τ a v).rel) A.ty u hp ρ τ x t v
            w υ)
        exact congrArg₂ (fun P Q => Y = Value.fn _ _ P ∧ κ = Value.fn _ _ Q) e₁ e₂
  | id A a b x y ih =>
      intro c' ρ
      refine Rel.ext ?_ rfl
      funext c'' τ t z
      simp only [res, rel, ih, ty_res, Rel.res_res, Value.res_res]
      rw [← Map.subst_comp A.ty, ← Map.subst_comp a, ← Map.subst_comp b]
      simp only [Rel.res, ← Map.assoc]
  | univ => intros; rfl
  | el C =>
      intro c' ρ
      refine Rel.ext ?_ rfl
      funext c'' τ t x
      exact propext (exists_congr fun y => and_congr_right fun _ => IsElt.res_iff)
  | nat => intros; rfl

/-- The right values for a restricted code. -/
theorem rt_res (T : Code c) {c' : Stage S} (ρ : Map c' c) :
    (T.res ρ).Rt = fun c'' τ t x => T.Rt c'' (ρ.comp τ) t x := by
  funext c'' τ t x; rw [Rt, rel_res]; rfl

theorem rt_res_id (T : Code c) (ρ : Map c' c) {t : Tm S} {x : Value c'} :
    (T.res ρ).Rt c' (.id c') t x ↔ T.Rt c' ρ t x := by
  rw [rt_res]; dsimp only; rw [Map.comp_id]

/-- A right value has a typed term. -/
theorem Rt.has {T : Code c} {ρ : Map c' c} {t : Tm S} {x : Value c'} (H : T.Rt c' ρ t x) :
    c'.world.Has t (T.ty.subst ρ.sub) := by
  cases T with
  | base => obtain ⟨D, _, rfl⟩ := H; exact D.pt.2
  | fam => exact H.1
  | sig => exact H.1
  | pi => exact IsFn.has H
  | id => exact H.1
  | univ => obtain ⟨C, _, rfl⟩ := H; exact C.pt.2
  | el C => obtain ⟨y, _, h⟩ := H; exact h.has
  | nat => obtain ⟨n, _, p, hp⟩ := H; exact hp.regular.2.id_inv.2.2

/-- **Right values and lifts are stable under restriction.** -/
theorem Good.stable {T : Code c} (hT : T.Good) : T.rel.Stable := by
  induction T with
  | base =>
      constructor
      · rintro c' c'' ρ t _ ⟨D, rfl, rfl⟩ τ; exact ⟨_, rfl, rfl⟩
      · rintro c' c'' A a b p u h hp ρ _ _ _ ⟨D, Y, κ, rfl, rfl, rfl, H⟩ τ
        exact ⟨_, _, _, rfl, rfl, rfl, (H.res τ.map).along τ.fn⟩
  | fam F a =>
      constructor
      · rintro c' c'' ρ t _ ⟨ht, rfl⟩ τ
        exact ⟨by rw [Map.subst_comp]; exact ht.sub τ.map, rfl⟩
      · intros; trivial
  | sig A B₀ B ih ih' =>
      have hA := ih hT.1
      constructor
      · rintro c' c'' ρ t _ ⟨ht, y, z, rfl, hy, hz⟩ τ
        obtain ⟨g, _, n⟩ := hT.2 _ _ _ _ hy
        refine ⟨?_, _, _, Value.res_pair _ _ _, hA.rt hy τ, ?_⟩
        · have := ht.sub τ.map
          simp only [Exp.subst, Exp.subst_subst, Exp.lift_subst] at this
          exact this
        · have := (ih' _ _ _ _ g).rt hz τ
          change (B c'' (ρ.comp τ) ((Exp.fst t).subst τ.sub) (y.res τ)).Rt _ _ _ _
          rw [n _ τ, rt_res_id]; exact this
      · rintro c' c'' A' a b p u h hp ρ _ _ _ ⟨x₁, x₂, Y₁, Y₂, κ₁, κ₂, e, l, rfl, rfl, rfl, hY, hκ,
          s, he,
          rfl, fl, s', C⟩ τ
        obtain ⟨g, _, n⟩ := hT.2 _ _ _ _ hY
        obtain ⟨g', _, n'⟩ := hT.2 _ _ _ _ hκ
        have eb : (u.subst (inst₂ b p)).subst τ.sq.sub = (u.subst (lift (lift τ.sub))).subst
          (inst₂ (b.subst τ.sub) (p.subst τ.sub)) := Tm.subst_inst₂ u b p τ.sub
        have em : (ρ.comp ((c'.at h hp).comp c'.pr)).comp τ.sq = (ρ.comp (Stage.over h τ)).comp
            ((c''.at (h.sub τ.map) (hp.sub' τ.map)).comp c''.pr) := by
          rw [Map.assoc, Map.assoc, Map.assoc, Stage.pr_comp, ← Map.assoc (c'.at h hp),
            ← Stage.over_at, Map.assoc]
        have hY' := hA.rt hY (Stage.over h τ)
        have hκ' := hA.rt hκ τ.sq
        have n₁ := n _ (Stage.over h τ)
        have n₂ := n' _ τ.sq
        rw [Exp.subst, Stage.over_sub] at hY' n₁
        rw [Exp.subst, eb, em] at hκ' n₂
        refine ⟨x₁.res τ, _, Y₁.res (Stage.over h τ), Y₂.res (Stage.over h τ), κ₁.res τ.sq, κ₂.res
          τ.sq,
          e.res τ.sq, l.res τ.sq, Value.res_pair _ _ _, rfl, rfl, hY', hκ', hA.std s τ, ?_, ?_,
            fl.res_sq τ, ?_, ?_⟩
        · have := (ih' _ _ _ _ g').rt he τ.sq
          rw [Exp.subst, eb] at this
          rw [n₂]
          exact ((rt_res_id _ _).2 this :)
        · rw [Value.res_res, Stage.side_comp, Value.res_res]
        · have G := ih' _ _ _ _ g
          have := Rel.Lift.res G (G.res _) s' τ
          rw [n₁, rel_res, ← Rel.atEnd_res, Value.res_res, Stage.side_comp, ← Value.res_res]
          exact this
        · have := C.res ((ih' _ _ _ _ g').res _) τ
          rw [Exp.subst, show (u.subst (inst₂ b p)).subst τ.sub = _ from eb] at this
          rw [n₂, rel_res, Rel.res_res, Stage.bits₃_res, ← Rel.res_res]
          exact this
  | pi A B₀ B ih ih' =>
      have hA := ih hT.1
      constructor
      · rintro c' c'' ρ f x H τ
        have ef : ∀ {c₃ : Stage S} (υ : Map c₃ c''), (f.subst τ.sub).subst υ.sub =
          f.subst (τ.comp υ).sub := fun υ => (Map.subst_comp _ _ _).symm
        refine ⟨?_, H.shape, fun {c₃ υ a v} hv => ?_, fun h => ?_, fun h h' => ?_, fun h υ => ?_⟩
        · have := H.has.sub τ.map
          simp only [Exp.subst, Exp.subst_subst, Exp.lift_subst] at this
          exact this
        · have hv' : (A.rel.res ρ).rt c₃ (τ.comp υ) a v := by
            change A.rel.rt _ _ _ _; rw [← Map.assoc]; exact hv
          obtain ⟨w, hw, r⟩ := H.exists hv'
          refine ⟨w, Value.app_res.2 hw, ?_⟩
          rw [ef, Map.assoc]; exact r
        · have := H.arg (Value.app_res.1 h)
          change A.rel.rt _ _ _ _; rw [Map.assoc]; exact this
        · exact H.unique (Value.app_res.1 h) (Value.app_res.1 h')
        · have := H.res (Value.app_res.1 h) υ
          rw [Value.app_res, ← Map.assoc]; exact this
      · rintro c' c'' A' a b p u h hp ρ x _ _ ⟨rfl, rfl⟩ τ
        constructor
        · refine Value.fn_ext rfl rfl fun c₃ υ t v w => ?_
          rw [Value.app_res, Value.app_fn, Value.app_fn, ← lifted_over]
        · refine Value.fn_ext rfl rfl fun c₃ υ t v w => ?_
          rw [Value.app_res, Value.app_fn, Value.app_fn, ← linked_over]
  | id A a b x y ih =>
      have hA := ih hT.1
      constructor
      · rintro c' c'' ρ q _ ⟨hq, z, rfl, hz, e, m⟩ τ
        refine ⟨by simp only [Map.subst_comp]; exact hq.sub τ.map, _, Value.res_path _ _, ?_, ?_,
          ?_⟩
        · have := hA.rt hz τ.sq
          rw [Map.assoc, Stage.pr_comp, ← Map.assoc] at this
          rw [Map.subst_comp]; exact this
        · rw [Value.res_res, Stage.side_comp, ← Value.res_res, e, Value.res_res]
        · have := Rel.Mv.res (hA.res ρ) m τ
          rw [Rel.res_res, Value.res_res x, Value.res_res z, ← Stage.side_comp, ← Value.res_res z]
            at this
          simp only [Map.subst_comp]; exact this
      · intros; trivial
  | univ =>
      constructor
      · rintro c' c'' ρ t _ ⟨C, rfl, rfl⟩ τ; exact ⟨_, rfl, rfl⟩
      · rintro c' c'' A a b p u h hp ρ _ _ _ ⟨C, Y, κ, rfl, rfl, rfl, H⟩ τ
        exact ⟨_, _, _, rfl, rfl, rfl, (H.res τ.map).along τ.fn⟩
  | el C =>
      constructor
      · rintro c' c'' ρ t _ ⟨y, rfl, h⟩ τ; exact ⟨_, rfl, h.res τ.map τ.fn⟩
      · intros; trivial
  | nat =>
      constructor
      · rintro c' c'' ρ t _ ⟨n, rfl, p, hp⟩ τ
        have := hp.sub τ.map
        rw [Exp.subst, Exp.subst, numeral_subst] at this
        exact ⟨n, rfl, _, this⟩
      · intros; trivial

/-- **Right values are stable under restriction.** -/
theorem Good.mono {T : Code c} (hT : T.Good) {ρ : Map c' c} {t : Tm S} {x : Value c'}
    (h : T.Rt c' ρ t x) (τ : Map c'' c') : T.Rt c'' (ρ.comp τ) (t.subst τ.sub) (x.res τ) :=
  hT.stable.rt h τ

theorem Good.res {T : Code c} (hT : T.Good) : ∀ {c' : Stage S} (ρ : Map c' c), (T.res ρ).Good := by
  induction T with
  | base => intros; trivial
  | fam => intros; trivial
  | sig A B₀ B ih ih' | pi A B₀ B ih ih' =>
      intro c' ρ
      refine ⟨ih hT.1 ρ, fun c'' τ t x hx => ?_⟩
      rw [rt_res] at hx
      obtain ⟨g, e, n⟩ := hT.2 _ _ _ _ hx
      refine ⟨g, e.trans ?_, fun c''' υ => ?_⟩
      · rw [Exp.subst_subst]
        refine Exp.subst_congr _ ?_
        rintro (_ | i)
        · rfl
        · change _ = (ρ.sub i).wk.subst _
          exact (Exp.subst_ren (ρ.sub i) Nat.succ (cons t τ.sub)).symm
      · have := n _ υ
        rw [Map.assoc] at this; exact this
  | id A a b x y ih =>
      intro c' ρ
      refine ⟨ih hT.1 ρ, ?_, ?_⟩
      · rw [rt_res_id]; exact hT.1.mono hT.2.1 ρ
      · rw [rt_res_id]; exact hT.1.mono hT.2.2 ρ
  | univ => intros; trivial
  | el C => intros; trivial
  | nat => intros; trivial

end Code

end ComputationalPaths.DependentPath
