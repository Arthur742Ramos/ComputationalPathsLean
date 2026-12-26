/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Realign

/-!
# The universe has composition

A partial code on an open box has a code at the other end (`Univ.fib`).  The composite is a glued
type: the given end, glued along the transports of the full lines.  These are equivalences
(`AlongTriv.lean`), so the glued type has composition, and it is realigned to have the given codes
on the box (`compU_full`).
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St} {Γ : Psh.{v}}

/-- Codes on an open box over a stage. -/
structure Box (e : Bool) (K : St) where
  chi : Sieve K
  at' : {L : St} → (f : L → St.dbl K) → (chi.box e).mem f → U.{u}.obj L
  res : ∀ {L M : St} (f : L → St.dbl K) (g : M → L) (m) (m'), U.res g (at' f m) = at' (f ∘ g) m'

theorem Box.ext {e : Bool} {χ : Sieve K} (a b : {L : St} → (f : L → St.dbl K) → (χ.box e).mem f →
    U.{u}.obj L) (h : ∀ {L : St} (f : L → St.dbl K) m, a f m = b f m) (r r') :
    (⟨χ, a, r⟩ : Box e K) = ⟨χ, b, r'⟩ := by
  obtain rfl : @a = @b := by funext L f m; exact h f m
  rfl

/-- The presheaf of open boxes of codes. -/
@[reducible] def W (e : Bool) : Psh.{u + 1} where
  obj := Box.{u} e
  res := fun g X => ⟨X.chi.pull g, fun f m => X.at' (up g ∘ f) m, fun f h m m' =>
      X.res (up g ∘ f) h m m'⟩
  res_id := fun _ => rfl
  res_res := fun _ _ _ => rfl

/-- The boxes that are a full line. -/
def full (e : Bool) : Sub (W.{u} e) where
  mem := fun {K} X => X.chi.mem (id : K → K)
  res := fun f _ m => Sieve.comp _ f m

/-- The full lines. -/
def fl (e : Bool) : Trans.Lines (full.{u} e).psh U.{u} where
  map := fun x => x.1.at' id (.inl (x.1.chi.comp pr x.2))
  nat := fun f x => (x.1.res id (up f) _ _).symm

/-- The given end. -/
def ge (e : Bool) : Hom (W.{u} e) U.{u} where
  map := fun X => X.at' (side e id) (.inr fun _ => rfl)
  nat := fun f X => (X.res (side e id) f _ (.inr fun _ => rfl)).symm

theorem ends_eq (e : Bool) : (fl.{u} e).at e =
    ⟨fun x => (ge e).map ((full e).incl.map x), fun f x => (ge e).nat f x.1⟩ := by
  have h : ∀ {K : St} (x : (full.{u} e).psh.obj K), ((fl e).at e).map x = (ge e).map x.1 :=
    fun x => x.1.res id (side e id) _ _
  cases E : (fl.{u} e).at e with | mk m n =>
  have : @m = fun {K} x => (ge e).map ((full e).incl.map x) := by
    funext K x; have := h x; rw [E] at this; exact this
  subst this; rfl

theorem triv_of {Ξ : Psh.{w}} {Δ : Psh.{v}} {D : Ty.{u} Δ} (F : Fib D) (ℓ : Trans.Lines Ξ Δ)
    {i j : Bool} (hij : (!i) = j) {σ : Hom Ξ Δ} (h : ℓ.at j = σ) :
    Nonempty (Σ' w : Map (D.sub (ℓ.at i)) (D.sub σ), Triv (Fibre w)) := by
  subst h; exact ⟨⟨_, Trans.triv F ℓ hij⟩⟩

/-- Transport along the full lines is an equivalence to the given end. -/
noncomputable def eqv (e : Bool) := (triv_of El.fib.{u} (fl e) (Bool.not_not e) (ends_eq e)).some

/-- The type at the other end of a full line has composition. -/
def otherFib (e : Bool) : Fib (El.{u}.sub ((fl e).at (!e))) := El.fib.sub _

/-- The composite of a box of codes, as a family. -/
noncomputable def glued (e : Bool) :=
  GlueFib.aligned (Φ := full.{u} e) (P := El.sub (ge e)) (otherFib e) (El.fib.sub (ge e)) (eqv e).2

/-- **The composite of a box of codes.** -/
noncomputable def compU (e : Bool) (X : (W.{u} e).obj K) : U.{u}.obj K := cl (glued e).fib X

theorem compU_nat (e : Bool) (f : L → K) (X : (W.{u} e).obj K) :
    U.res f (compU e X) = compU e ((W e).res f X) := (cl_nat _ f X).symm

theorem compU_full (e : Bool) (X : (W.{u} e).obj K) (m : X.chi.mem (id : K → K)) :
    compU e X = X.at' (side (!e) id) (.inl m) := by
  let x : (full.{u} e).psh.obj K := ⟨X, m⟩
  refine ((glued e).code x).trans ((cl_sub El.fib _ x).trans ((cl_El _).trans ?_))
  exact X.res id (side (!e) id) _ _

/-- The universe as a type over any presheaf. -/
def Univ (Γ : Psh.{v}) : Ty.{u + 1} Γ where
  fam := fun {K} _ => FT.{u} K
  res := fun f _ _ X => U.res f X
  res_id := fun X _ => U.res_id X
  res_res := fun f g _ _ _ _ _ X => U.res_res f g X

/-- A partial code on a box. -/
def Part.boxOf {γ : Γ.obj (St.dbl K)} {χ : Sieve K} {e : Bool} (s : Part (Univ.{u} Γ) γ (χ.box e)) :
    (W.{u} e).obj K where
  chi := χ
  at' := fun f m => s.val f m rfl
  res := fun f g m m' => s.res f g m m' rfl (Γ.res_res f g γ).symm rfl

theorem Part.univ_val {γ : Γ.obj K} {ψ : Sieve K} (s : Part (Univ.{u} Γ) γ ψ) (f : L → K) (m m')
    {δ : Γ.obj L} (k : δ = Γ.res f γ) : s.val f m k = s.val f m' rfl := by subst k; rfl

/-- **The universe has composition.** -/
noncomputable def Univ.fib : Fib (Univ.{u} Γ) where
  comp := fun γ χ e s _ _ => compU e s.boxOf
  ext := fun γ χ e s _ k _ f m _ l n => by
    refine (compU_nat e f _).trans ((compU_full e _ m).trans ?_)
    exact (s.univ_val (side (!e) f) (.inl m) (.inl m) n).symm
  nat := fun γ χ e s _ k _ g _ l _ m n => by
    refine (compU_nat e g _).trans (congrArg (compU e) ?_)
    subst l
    have h : ∀ {M : St} (f : M → St.dbl _) (i : ((χ.pull g).box e).mem f),
        s.val (up g ∘ f) i rfl = (s.pull (up g) rfl ((χ.pull g).box e) fun _ h => h).val f i rfl :=
      fun f i => (s.univ_val (up g ∘ f) i i (Γ.res_res ..)).symm
    exact Box.ext _ _ h _ _

end ComputationalPaths.DependentPath.Corner
