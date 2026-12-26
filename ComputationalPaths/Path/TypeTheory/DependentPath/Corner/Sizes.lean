/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Functions
import Mathlib.Logic.Small.Basic
import Mathlib.Logic.Small.Defs

/-!
# Change of the fibres, and the universe as a type over a stage

* `Fm.shrink`: a type with small fibres has a copy in a lower universe.  `Fm.shrinkNames` has the
  maps in both directions.
* `Fm.toFT`, `FT.toFm`: the two forms of a small type over a stage, in `Codes.lean` and in
  `Fm.lean`.
* `Fm.univ`: the universe as a type over a stage.  Its elements are the types over that stage.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

/-- A type with other names for its elements. -/
structure Names (X : Fm.{u} K) (F : {L : St} → (L → K) → Type w) where
  i : {L : St} → {x : L → K} → F x → X.fam x
  j : {L : St} → {x : L → K} → X.fam x → F x
  ij : ∀ {L : St} {x : L → K} (a : X.fam x), i (j a) = a
  ji : ∀ {L : St} {x : L → K} (a : F x), j (i a) = a

namespace Names
variable {X : Fm.{u} K} {F : {L : St} → (L → K) → Type w} (e : Names X F)

/-- The family with the new fibres. -/
@[reducible] def pre : Pre.{w} K where
  fam := F
  res := fun f _ a => e.j (X.res f (e.i a))
  res_id := fun a => (congrArg e.j (X.res_id _)).trans (e.ji a)
  res_res := fun f g _ _ => congrArg e.j ((congrArg (X.res g) (e.ij _)).trans (X.res_res f g _))

/-- A partial element, seen in the old fibres. -/
def back {γ : L → K} {ψ : Sieve L} (s : Pt e.pre γ ψ) : Pt X.toPre γ ψ where
  at' := fun f m => e.i (s.at' f m)
  res := fun f g m m' => (e.ij _).symm.trans (congrArg e.i (s.res f g m m'))

/-- The type with the other names. -/
def fm : Fm.{w} K where
  toPre := e.pre
  comp := fun γ χ b s => e.j (X.comp γ χ b (e.back s))
  ext := fun γ χ b _ _ f m => (congrArg (fun a => e.j (X.res f a)) (e.ij _)).trans
    ((congrArg e.j (X.ext γ χ b _ f m)).trans (e.ji _))
  nat := fun γ χ b s _ g => (congrArg (fun a => e.j (X.res g a)) (e.ij _)).trans
    (congrArg e.j (X.nat γ χ b (e.back s) g))
end Names

/-- The same type in the next universe. -/
def Fm.ulift (X : Fm.{u} K) : Fm.{u + 1} K :=
  Names.fm (X := X) (F := fun x => ULift.{u + 1} (X.fam x)) ⟨ULift.down, ULift.up, fun _ =>
      rfl, fun _ => rfl⟩

theorem Fm.ulift_sub (X : Fm.{u} K) (f : L → K) : X.ulift.sub f = (X.sub f).ulift := rfl

/-- All fibres are small. -/
def Pre.IsSmall (X : Pre.{u + 1} K) : Prop := ∀ {L : St} (x : L → K), Small.{u} (X.fam x)

theorem Pre.IsSmall.sub {X : Pre.{u + 1} K} (h : X.IsSmall) (f : L → K) : (X.sub f).IsSmall :=
  fun x => h (f ∘ x)

/-- The names in the smaller universe. -/
noncomputable def Fm.shrinkNames (X : Fm.{u + 1} K) (h : X.toPre.IsSmall) :
    Names X fun x => @Shrink.{u} (X.fam x) (h x) :=
  ⟨fun {_ x} => (@equivShrink _ (h x)).symm, fun {_ x} => @equivShrink _ (h x),
    fun {_ x} => (@equivShrink _ (h x)).symm_apply_apply, fun {_ x} =>
    (@equivShrink _ (h x)).apply_symm_apply⟩

/-- **The same type in the smaller universe.** -/
noncomputable def Fm.shrink (X : Fm.{u + 1} K) (h : X.toPre.IsSmall) : Fm.{u} K :=
  (X.shrinkNames h).fm

theorem Fm.shrink_sub (X : Fm.{u + 1} K) (h : X.toPre.IsSmall) (f : L → K) :
    (X.shrink h).sub f = (X.sub f).shrink (h.sub f) := rfl

/-! ## The two forms of a type over a stage -/

/-- A type in the first form. -/
def Fm.toFT (X : Fm.{u} K) : FT.{u} K where
  ty :=
    { fam := X.fam
      res := fun f _ h a => X.tp h.symm (X.res f a)
      res_id := fun a h => X.res_id a
      res_res := fun f g _ _ h h' k a => by subst h; subst h'; exact X.res_res f g a }
  fib :=
    { comp := fun γ χ e s _ k => X.tp k.symm (X.comp γ χ e ⟨fun f m => s.val f m rfl,
        fun f g m m' => s.res f g m m' rfl rfl rfl⟩)
      ext := fun γ χ e s _ k _ f m _ l n => by
        subst k; subst l; exact X.ext γ χ e _ f m
      nat := fun γ χ e s _ k _ g _ l _ m n => by
        subst k; subst l; subst m; exact X.nat γ χ e _ g }

/-- A partial element in the first form. -/
def Pt.toPart (X : FT.{u} K) {γ : L → K} {ψ : Sieve L}
    (at' : {M : St} → (f : M → L) → ψ.mem f → X.ty.fam (γ ∘ f))
    (res : ∀ {M N : St} (f : M → L) (g : N → M) (m : ψ.mem f) (m' : ψ.mem (f ∘ g)),
      X.ty.res g rfl (at' f m) = at' (f ∘ g) m') : Part X.ty γ ψ where
  val := fun f m _ k => X.ty.res id k (at' f m)
  res := fun f g m m' _ _ k l n => by
    subst k; subst l
    refine (congrArg (X.ty.res g _) (X.ty.res_id _ _)).trans ((res f g m m').trans ?_)
    exact (X.ty.res_id _ _).symm

/-- A type in the second form. -/
def FT.toFm (X : FT.{u} K) : Fm.{u} K where
  fam := X.ty.fam
  res := fun f _ a => X.ty.res f rfl a
  res_id := fun a => X.ty.res_id a rfl
  res_res := fun f g _ a => X.ty.res_res f g rfl rfl rfl a
  comp := fun γ χ e s => X.fib.comp γ χ e (Pt.toPart X s.at' s.res) rfl
  ext := fun γ χ e _ _ f m => (X.fib.ext γ χ e _ rfl f m rfl rfl).trans (X.ty.res_id _ _)
  nat := fun _ _ _ _ _ g => X.fib.nat' _ g rfl rfl rfl (fun _ => Iff.rfl) fun _ _ _ _ _ _ => rfl

theorem Fm.toFm_toFT (X : Fm.{u} K) : X.toFT.toFm = X := by
  have : ∀ {L : St} (γ : St.dbl L → K) (χ e) (s : Pt X.toPre γ (Sieve.box χ e)),
      X.toFT.toFm.comp γ χ e s = X.comp γ χ e s := fun γ χ e s =>
    X.comp_congr (fun _ => Iff.rfl) fun f i j => (X.res_id _).symm
  rcases X with ⟨X, c, e, n⟩
  unfold Fm.toFT FT.toFm at *
  congr 1
  funext L γ χ e s
  exact this γ χ e s

theorem Fm.toFT_sub (X : Fm.{u} K) (f : L → K) : (X.sub f).toFT = U.res f X.toFT :=
  FT.eq (fun _ => rfl) (fun _ _ _ => rfl) fun _ _ _ _ t h =>
    X.comp_congr (fun _ => Iff.rfl) fun g i _ => (X.res_id (t.val g i rfl)).trans (h g i)

theorem FT.toFm_sub (X : FT.{u} K) (f : L → K) : (U.res f X).toFm = X.toFm.sub f := by
  have h : (U.res f X).toFm.toFT = (X.toFm.sub f).toFT := by
    rw [Fm.toFT_sub]
    refine FT.eq (fun _ => rfl) (fun _ _ _ => rfl) fun γ χ e s t h => ?_
    refine X.fib.congr _ (fun _ => Iff.rfl) fun g i j η a b => ?_
    subst a
    refine (X.ty.res_id _ _).trans ((X.ty.res_id (t.val g i rfl) _).trans ((h g j).trans ?_))
    exact ((X.ty.res_id _ _).trans (X.ty.res_id _ _)).symm
  rw [← Fm.toFm_toFT (U.res f X).toFm, h, Fm.toFm_toFT]

/-! ## The universe -/

/-- A box of codes in the first form. -/
def univBox {χ : Sieve L} {e : Bool} (at' : {M : St} → (f : M → St.dbl L) →
    (χ.box e).mem f → Fm.{u} M)
    (res : ∀ {M N : St} (f : M → St.dbl L) (g : N → M) (m) (m'), (at' f m).sub g = at' (f ∘ g) m') :
    (W.{u} e).obj L where
  chi := χ
  at' := fun f m => (at' f m).toFT
  res := fun f g m m' => ((at' f m).toFT_sub g).symm.trans (congrArg Fm.toFT (res f g m m'))

/-- **The universe**, over any stage. -/
noncomputable def Fm.univ (K : St) : Fm.{u + 1} K where
  fam := fun {L} _ => Fm.{u} L
  res := fun f _ A => A.sub f
  res_id := fun _ => rfl
  res_res := fun _ _ _ _ => rfl
  comp := fun γ χ e s => (compU e (univBox s.at' s.res)).toFm
  ext := fun γ χ e s _ f m => by
    refine (FT.toFm_sub _ f).symm.trans ?_
    refine (congrArg FT.toFm ((compU_nat e f _).trans (compU_full e _ m))).trans ?_
    exact Fm.toFm_toFT _
  nat := fun γ χ e s _ g => by
    refine (FT.toFm_sub _ g).symm.trans (congrArg FT.toFm ?_)
    exact compU_nat e g _

theorem Fm.univ_sub (f : L → K) : (Fm.univ.{u} K).sub f = Fm.univ L := rfl

end ComputationalPaths.DependentPath.Corner
