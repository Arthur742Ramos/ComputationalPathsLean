/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Codes

/-!
# Realignment

A type with composition that agrees with `T` over a part of the base up to an isomorphism can be
changed so that it has the same code as `T` over that part.

* `Aligned`: such an isomorphism, and `Aligned.ty`, the changed type.
* `Aligned.code`: over the part, its code is that of `T`.
* `GlueFib.aligned`: a glued type is aligned with `T`.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St} {Γ : Psh.{v}} {Φ : Sub Γ} {T : Ty.{u} Φ.psh}

/-! ## Transport of structure -/

section
variable {E : Ty.{u} Γ} (F : {K : St} → Γ.obj K → Type u)
    (i : {K : St} → (γ : Γ.obj K) → F γ → E.fam γ)
  (j : {K : St} → (γ : Γ.obj K) → E.fam γ → F γ) (ij : ∀ {K : St} (γ : Γ.obj K) a, i γ (j γ a) = a)
  (ji : ∀ {K : St} (γ : Γ.obj K) a, j γ (i γ a) = a)

/-- The type `F`, with the structure of `E`. -/
def Ty.tr : Ty.{u} Γ where
  fam := F
  res := fun f _ h a => j _ (E.res f h (i _ a))
  res_id := fun a h => by rw [E.res_id, ji]
  res_res := fun f g _ _ h h' k a => by rw [ij, E.res_res]

/-- A partial element, seen in `E`. -/
def Part.tr {γ : Γ.obj K} {ψ : Sieve K} (s : Part (Ty.tr F i j ij ji) γ ψ) : Part E γ ψ where
  val := fun f m _ k => i _ (s.val f m k)
  res := fun f g m m' _ _ a b c => by
    rw [← s.res f g m m' a b c]; exact (ij _ _).symm

/-- It has composition. -/
def Fib.tr (hE : Fib E) : Fib (Ty.tr F i j ij ji) where
  comp := fun γ χ e s _ k => j _ (hE.comp γ χ e (s.tr F i j ij ji) k)
  ext := fun γ χ e _ _ k _ f m _ l n =>
    (congrArg (fun a => j _ (E.res f l a)) (ij _ _)).trans
      ((congrArg (j _) (hE.ext γ χ e _ k f m l n)).trans (ji _ _))
  nat := fun γ χ e s _ k _ g _ l _ m n =>
    (congrArg (fun a => j _ (E.res g m a)) (ij _ _)).trans
      (congrArg (j _) (hE.nat γ χ e (s.tr F i j ij ji) k g l m n))
end

/-! ## Realignment -/

/-- A family that agrees with `T` on a part up to an isomorphism that keeps the structure. -/
structure Aligned {E : Ty.{u} Γ} (hE : Fib E) (hT : Fib T) where
  p : {K : St} → (x : Φ.psh.obj K) → E.fam x.1 → T.fam x
  q : {K : St} → (x : Φ.psh.obj K) → T.fam x → E.fam x.1
  pq : ∀ {K : St} (x : Φ.psh.obj K) a, p x (q x a) = a
  qp : ∀ {K : St} (x : Φ.psh.obj K) a, q x (p x a) = a
  res : ∀ {K L : St} (f : L → K) (x : Φ.psh.obj K) (y : Φ.psh.obj L) (h : y = Φ.psh.res f x) (h') a,
    p y (E.res f h' a) = T.res f h (p x a)
  comp : ∀ {K : St} (x : Φ.psh.obj (St.dbl K)) (χ : Sieve K) (e : Bool)
    (s : Part E x.1 (χ.box e)) (t : Part T x (χ.box e))
    (_ : ∀ {L : St} (f : L → St.dbl K) (m) (y : Φ.psh.obj L) (h) (h'),
      t.val f m (δ := y) h = p y (s.val f m h')) (z : Φ.psh.obj K) (h) (h'),
    p z (hE.comp x.1 χ e s h') = hT.comp x χ e t h

namespace Aligned
variable {E : Ty.{u} Γ} {hE : Fib E} {hT : Fib T} (al : Aligned hE hT)

variable (T E) in
open Classical in
/-- The fibres: those of `T` where possible. -/
noncomputable def F (γ : Γ.obj K) : Type u := if h : Φ.mem γ then T.fam
    (⟨γ, h⟩ : Φ.psh.obj K) else E.fam γ

theorem F_on (x : Φ.psh.obj K) : F T E x.1 = T.fam x := dif_pos x.2

theorem F_off {γ : Γ.obj K} (h : ¬ Φ.mem γ) : F T E γ = E.fam γ := dif_neg h

open Classical in

/-- From the realigned fibre to that of `E`. -/
noncomputable def i (γ : Γ.obj K) (a : F T E γ) : E.fam γ :=
  if h : Φ.mem γ then al.q ⟨γ, h⟩ (cast (F_on ⟨γ, h⟩) a) else cast (F_off h) a

open Classical in

/-- From the fibre of `E` to the realigned one. -/
noncomputable def j (γ : Γ.obj K) (a : E.fam γ) : F T E γ :=
  if h : Φ.mem γ then cast (F_on ⟨γ, h⟩).symm (al.p ⟨γ, h⟩ a) else cast (F_off h).symm a

theorem ij (γ : Γ.obj K) (a : E.fam γ) : al.i γ (al.j γ a) = a := by
  by_cases h : Φ.mem γ
  · rw [i, dif_pos h, j, dif_pos h, cast_cast, cast_eq, al.qp]
  · rw [i, dif_neg h, j, dif_neg h, cast_cast, cast_eq]

theorem ji (γ : Γ.obj K) (a : F T E γ) : al.j γ (al.i γ a) = a := by
  by_cases h : Φ.mem γ
  · rw [i, dif_pos h, j, dif_pos h, al.pq, cast_cast, cast_eq]
  · rw [i, dif_neg h, j, dif_neg h, cast_cast, cast_eq]

theorem p_i (x : Φ.psh.obj K) (a : F T E x.1) : al.p x (al.i x.1 a) = cast (F_on x) a := by
  rw [i, dif_pos x.2, al.pq]

theorem p_j (x : Φ.psh.obj K) (a : E.fam x.1) : cast (F_on x) (al.j x.1 a) = al.p x a := by
  rw [← al.p_i, al.ij]

/-- The realigned family. -/
noncomputable def ty : Ty.{u} Γ := Ty.tr (F T E) al.i al.j al.ij al.ji

/-- It has composition. -/
noncomputable def fib : Fib al.ty := Fib.tr (F T E) al.i al.j al.ij al.ji hE

/-- **On the part, the realigned family has the code of `T`.** -/
theorem code (x : Φ.psh.obj K) : cl al.fib x.1 = cl hT x := by
  refine FT.eq' (fun f a => cast (F_on (Φ.psh.res f x)) a) (fun f => F_on (Φ.psh.res f x))
    (fun _ _ => rfl) (fun f z a => ?_) fun γ χ e s t h => ?_
  · refine (al.p_j (Φ.psh.res (z ∘ f) x) _).trans ((al.res f (Φ.psh.res z x) _
      (Φ.psh.res_res z f x).symm _ _).trans ?_)
    exact congrArg (T.res f _) (al.p_i (Φ.psh.res z x) a)
  · refine (al.p_j (Φ.psh.res (γ ∘ side (!e) id) x) _).trans ?_
    refine al.comp (Φ.psh.res γ x) χ e _ _ ?_ _ _ _
    intro L f m y a b
    have e₁ : y = Φ.psh.res (γ ∘ f) x := a.trans (Φ.psh.res_res γ f x)
    subst e₁
    refine (T.res_id _ _).trans ((h f m).trans ?_)
    refine Eq.trans ?_ (al.p_i _ _).symm
    exact congrArg (cast _) ((al.ty.res_id _ _).symm)

end Aligned

/-! ## The glued type on the part -/

namespace GlueFib
variable {P : Ty.{u} Γ} {w : Map T (P.sub Φ.incl)}

/-- An element from its part. -/
def back (x : Φ.psh.obj K) (t : T.fam x) : (Glue w).fam x.1 :=
  .mk w (w.map t) (fun f _ => T.res f rfl t) (fun _ _ _ _ => T.res_res ..) fun f _ => w.nat f rfl t

theorem back_at (x : Φ.psh.obj K) (t : T.fam x) : (back (w := w) x t).at' id
    (Γ.res_id _).symm = t :=
  (T.res_res id id _ _ (Φ.psh.res_id _).symm t).trans (T.res_id _ _)

theorem at_back (x : Φ.psh.obj K) (a : (Glue w).fam x.1) :
    back x (GlueEl.at' a id (Γ.res_id _).symm) = a :=
  GlueEl.ext ((a.map_at' id _).trans (P.res_id _ _)) fun f h =>
    (a.res_at' id f _ rfl rfl).trans (a.at'_rfl f h)

theorem compG_on (hT : Fib T) (hP : Fib P) (tw : Triv (Fibre w)) (x : Φ.psh.obj (St.dbl K))
    {χ : Sieve K} {e : Bool} (s : Part (Glue w) x.1 (χ.box e)) (t : Part T x (χ.box e))
    (h : ∀ {L : St} (f : L → St.dbl K) (m) (y : Φ.psh.obj L) (h) (h'),
      t.val f m (δ := y) h = GlueEl.at' (s.val f m h') id (Γ.res_id _).symm)
    (z : Φ.psh.obj K) (k : z = Φ.psh.res (side (!e) id) x) (k') :
    GlueEl.at' (compG hT hP tw s k') id (Γ.res_id z.1).symm = hT.comp x χ e t k := by
  have m : Φ.mem (Γ.res (up id) x.1) := Φ.res _ x.2
  have m' : Φ.mem (Γ.res id z.1) := Φ.res _ z.2
  have E := congrArg FibreEl.el (pt_right hT hP tw s id (z := zOf hP s k' id m')
    (Γ.join (side (!e) id) id (congrArg (Γ.res id) k')) rfl m)
  refine (congrArg (T.res id _) E).trans ?_
  have q : (⟨Γ.res (up id) x.1, m⟩ : Φ.psh.obj (St.dbl K)) = Φ.psh.res (up id) x := rfl
  refine (tE_nat hT s id m id (z := ⟨Γ.res id z.1, m'⟩) ((Γ.res_id _).trans k') _ k').trans ?_
  refine ((T.res_id _ (Φ.psh.res_id _).symm).symm.trans ?_).symm
  refine hT.nat' _ id rfl _ _ (fun _ => Iff.rfl) fun f i j η a b => ?_
  exact (h f j η b _).symm

/-- The glued type is aligned with `T`. -/
noncomputable def aligned (hT : Fib T) (hP : Fib P) (tw : Triv (Fibre w)) :
    Aligned (hT.glue hP tw) hT where
  p := fun _ a => GlueEl.at' a id (Γ.res_id _).symm
  q := back
  pq := back_at
  qp := at_back
  res := fun f _ _ h h' a =>
    (GlueEl.at'_res a f h' id _ h').trans
      (a.res_at' id f _ h (congrArg Subtype.val h)).symm
  comp := fun x _ _ s t h z k k' => compG_on hT hP tw x s t h z k k'

end GlueFib

end ComputationalPaths.DependentPath.Corner
