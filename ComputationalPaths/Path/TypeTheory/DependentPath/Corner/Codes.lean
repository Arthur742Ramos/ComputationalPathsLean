/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.AlongTriv
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.GlueComp

/-!
# The universe of small types with composition

* `FT K`: a small type with composition over the stage `K`.  Types with the same elements and the
  same structure are equal (`FT.eq'`).
* `U`: the presheaf of these types.  `cl F` is the code of a type with composition, and `El` the
  type of a code.
* `cl_El`: every code is the code of its type, on the nose.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St} {Δ : Psh.{w}} {Γ : Psh.{v}} {A : Ty.{u} Γ}

/-! ## Base change of composition -/

/-- A partial element, seen over the base. -/
def Part.push (σ : Hom Δ Γ) {γ : Δ.obj K} {ψ : Sieve K} (s : Part (A.sub σ) γ ψ) :
    Part A (σ.map γ) ψ where
  val := fun f m _ k => A.res id (k.trans ((σ.nat f γ).symm.trans (Γ.res_id _).symm))
      (s.val f m rfl)
  res := fun f g m m' δ ε a b c => by
    have q : σ.map (Δ.res g (Δ.res f γ)) = Γ.res g (σ.map (Δ.res f γ)) := σ.nat ..
    have E := s.res f g m m' rfl (Δ.res_res f g γ).symm rfl
    rw [← E]
    refine (A.res_res id g _ _ (by rw [b, a, σ.nat]; rfl) _).trans ?_
    exact (A.res_res g id _ _ (by rw [c, σ.nat, Γ.res_res]; rfl) _).symm

theorem Part.push_val (σ : Hom Δ Γ) {γ : Δ.obj K} {ψ : Sieve K} (s : Part (A.sub σ) γ ψ)
    (f : L → K) (m) {δ : Δ.obj L} (k : δ = Δ.res f γ) (k') :
    (s.push σ).val f m (δ := σ.map δ) k' = s.val f m k := by
  subst k; exact A.res_id _ _

/-- Composition after a change of base. -/
def Fib.sub (F : Fib A) (σ : Hom Δ Γ) : Fib (A.sub σ) where
  comp := fun γ χ e s _ k => F.comp (σ.map γ) χ e (s.push σ) (by rw [k, σ.nat])
  ext := fun γ χ e s δ k L f m ε l n => by
    refine (F.ext _ _ _ _ _ f m (by rw [l, σ.nat]) (by rw [n, σ.nat])).trans ?_
    exact s.push_val σ _ _ n _
  nat := fun γ χ e s δ k L g γ' l ε m n =>
    F.nat' _ g (by rw [l, σ.nat]) _ _ (fun _ => Iff.rfl) fun f i j η a b => by
      have q : σ.map (Δ.res f γ') = Γ.res id (σ.map (Δ.res (up g ∘ f) γ)) := by
        rw [Γ.res_id, l, Δ.res_res]
      have q' : η = Γ.res id (σ.map (Δ.res f γ')) := by rw [Γ.res_id, a, σ.nat]
      have e' : Δ.res f γ' = Δ.res (up g ∘ f) γ := by rw [l, Δ.res_res]
      have := s.push_val σ (up g ∘ f) j e' (by rw [q, Γ.res_id, σ.nat])
      change A.res id _ (s.val (up g ∘ f) _ _) = _
      rw [← this]
      exact (Part.push σ s).res (up g ∘ f) id _ j _ _ b

/-! ## The universe -/

/-- A small type with composition over a stage. -/
structure FT (K : St) where
  ty : Ty.{u} (y K)
  fib : Fib ty

theorem FT.eq {X Y : FT.{u} K} (i : ∀ {L : St} (x : L → K), X.ty.fam x = Y.ty.fam x)
    (hr : ∀ {L M : St} (f : M → L) (x : L → K) (a : X.ty.fam x),
      cast (i _) (X.ty.res f (δ := x ∘ f) rfl a) = Y.ty.res f rfl (cast (i x) a))
    (hc : ∀ {L : St} (γ : St.dbl L → K) (χ : Sieve L) (e : Bool) (s : Part X.ty γ (χ.box e))
      (t : Part Y.ty γ (χ.box e)), (∀ {M : St} (f : M → St.dbl L) (m),
        t.val f m (δ := γ ∘ f) rfl = cast (i _) (s.val f m rfl)) →
      cast (i _) (X.fib.comp γ χ e s (δ := γ ∘ side (!e) id) rfl) = Y.fib.comp γ χ e t rfl) :
    X = Y := by
  rcases X with ⟨⟨fam, res, r1, r2⟩, ⟨comp, c1, c2⟩⟩
  rcases Y with ⟨⟨fam', res', r1', r2'⟩, ⟨comp', c1', c2'⟩⟩
  obtain rfl : @fam = @fam' := by funext L x; exact i x
  obtain rfl : @res = @res' := by
    funext L M x f δ k a; cases k; exact hr f x a
  obtain rfl : @comp = @comp' := by
    funext L γ χ e s δ k; cases k
    exact hc γ χ e s s fun _ _ => rfl
  rfl

theorem Ty.cast_eq {γ γ' : Γ.obj K} (h : γ = γ') (a : A.fam γ) (e : A.fam γ = A.fam γ') (k) :
    cast e a = A.res id (δ := γ') k a := by subst h; exact (A.res_id _ _).symm

/-- Equality by maps that are casts. -/
theorem FT.eq' {X Y : FT.{u} K} (j : ∀ {L : St} (x : L → K), X.ty.fam x → Y.ty.fam x)
    (i : ∀ {L : St} (x : L → K), X.ty.fam x = Y.ty.fam x)
    (ij : ∀ {L : St} (x : L → K) (a : X.ty.fam x), cast (i x) a = j x a)
    (hr : ∀ {L M : St} (f : M → L) (x : L → K) (a : X.ty.fam x),
      j _ (X.ty.res f (δ := x ∘ f) rfl a) = Y.ty.res f rfl (j x a))
    (hc : ∀ {L : St} (γ : St.dbl L → K) (χ : Sieve L) (e : Bool) (s : Part X.ty γ (χ.box e))
      (t : Part Y.ty γ (χ.box e)), (∀ {M : St} (f : M → St.dbl L) (m),
        t.val f m (δ := γ ∘ f) rfl = j _ (s.val f m rfl)) →
      j _ (X.fib.comp γ χ e s (δ := γ ∘ side (!e) id) rfl) = Y.fib.comp γ χ e t rfl) :
    X = Y :=
  FT.eq i (fun f x a => (ij _ _).trans ((hr f x a).trans (congrArg _ (ij _ _).symm)))
    fun γ χ e s t h => (ij _ _).trans (hc γ χ e s t fun f m => (h f m).trans (ij _ _))

/-- A map between stages. -/
@[reducible] def yh (f : L → K) : Hom (y L) (y K) := ⟨fun x => f ∘ x, fun _ _ => rfl⟩

/-- A point as a map. -/
@[reducible] def yo (γ : Γ.obj K) : Hom (y K) Γ :=
    ⟨fun f => Γ.res f γ, fun f x => (Γ.res_res x f γ).symm⟩

/-- **The universe.** -/
@[reducible] def U : Psh.{u + 1} where
  obj := FT.{u}
  res := fun f X => ⟨X.ty.sub (yh f), X.fib.sub (yh f)⟩
  res_id := fun X => FT.eq (fun _ => rfl) (fun _ _ _ => rfl) fun γ χ e s t h =>
    X.fib.congr _ (fun _ => Iff.rfl) fun f i j η a b => by
      cases a; exact (h f i).trans (X.ty.res_id _ _).symm
  res_res := fun f g X => FT.eq (fun _ => rfl) (fun _ _ _ => rfl) fun γ χ e s t h =>
    X.fib.congr _ (fun _ => Iff.rfl) fun h' i j η a b => by
      cases a
      refine (X.ty.res_id _ _).trans ((h h' i).trans ?_)
      exact ((X.ty.res_id _ _).trans (X.ty.res_id _ _)).symm

/-- The code of a family at a point. -/
def cl (F : Fib A) (γ : Γ.obj K) : U.{u}.obj K := ⟨A.sub (yo γ), F.sub (yo γ)⟩

theorem cl_sub (F : Fib A) (σ : Hom Δ Γ) (x : Δ.obj K) : cl (F.sub σ) x = cl F (σ.map x) := by
  have q {L : St} (f : L → K) : Γ.res f (σ.map x) = Γ.res id (σ.map (Δ.res f x)) := by
    rw [Γ.res_id, σ.nat]
  refine FT.eq' (fun f => A.res id (q f)) (fun f => congrArg A.fam (σ.nat f x))
    (fun f a => A.cast_eq (σ.nat f x) a _ _) (fun f z a => ?_) fun γ χ e s t h => ?_
  · have e : Γ.res (z ∘ f) (σ.map x) = Γ.res f (σ.map (Δ.res z x)) := by rw [σ.nat, Γ.res_res]
    exact (A.res_res f id _ _ e a).trans (A.res_res id f _ _ e a).symm
  · refine F.nat' _ id (by rw [σ.nat]; exact (Γ.res_id _).symm) _ _ (fun _ => Iff.rfl) ?_
    intro M f i j η a b
    have e₁ : η = Γ.res (γ ∘ f) (σ.map x) := Γ.join γ f a
    have e₂ : η = σ.map (Δ.res (γ ∘ f) x) := by rw [e₁, σ.nat]
    subst e₂
    refine (congrArg (A.res id _) (h f i)).trans ?_
    refine (A.res_res id id _ _ (Γ.res_id _).symm _).trans ((A.res_id _ _).trans ?_)
    refine Eq.symm ((A.res_res id id _ _ (Γ.res_id _).symm _).trans (A.res_id _ _))

theorem cl_nat (F : Fib A) (f : L → K) (γ : Γ.obj K) : cl F (Γ.res f γ) = U.res f (cl F γ) := by
  have q {M : St} (g : M → L) : Γ.res (f ∘ g) γ = Γ.res id (Γ.res g (Γ.res f γ)) := by
    rw [Γ.res_id, Γ.res_res]
  refine FT.eq' (fun g => A.res id (q g)) (fun g => congrArg A.fam (Γ.res_res f g γ))
    (fun g a => A.cast_eq (Γ.res_res f g γ) a _ _) (fun g z a => ?_) fun α χ e s t h => ?_
  · exact (A.res_res g id _ _ (by simp only [Γ.res_res]; rfl) a).trans
      (A.res_res id g _ _ (by simp only [Γ.res_res]; rfl) a).symm
  · refine F.nat' _ id (by simp only [Γ.res_res]; rfl) _ _ (fun _ => Iff.rfl) ?_
    intro M g i j η a b
    have e₂ : η = Γ.res (α ∘ g) (Γ.res f γ) := Γ.join α g b
    subst e₂
    refine (congrArg (A.res id _) ((A.res_id _ _).trans (h g i))).trans ?_
    refine (A.res_res id id _ _ (Γ.res_id _).symm _).trans ((A.res_id _ _).trans ?_)
    refine Eq.symm (A.res_id _ _)

/-! ## The universal family -/

/-- The type of a code. -/
def El : Ty.{u} U.{u} where
  fam := fun X => X.ty.fam id
  res := fun {K L X} f Y h a => cast (by rw [h]; rfl) (X.ty.res f (δ := f) rfl a)
  res_id := fun {K X} a h => X.ty.res_id _ _
  res_res := fun {K L M X} f g Y Z h h' k a => by
    subst h; cases h'
    exact X.ty.res_res f g _ _ _ a

theorem El_res (X : U.{u}.obj K) (f : L → K) (a : El.fam X) :
    El.res f (δ := U.res f X) rfl a = X.ty.res f (δ := f) rfl a := rfl

/-- A partial element of the type of a code, seen in the code. -/
def Part.code {X : U.{u}.obj K} {ψ : Sieve K} (s : Part El X ψ) :
    Part X.ty (id : K → K) ψ where
  val := fun f m _ k => X.ty.res id k (s.val f m rfl)
  res := fun f g m m' δ ε a b c => by
    cases a; cases b
    have E := s.res f g m m' rfl (U.res_res f g X).symm rfl
    refine (congrArg (X.ty.res g _) (X.ty.res_id _ _)).trans (Eq.trans ?_ (X.ty.res_id _ _).symm)
    exact E

theorem Part.code_val {X : U.{u}.obj K} {ψ : Sieve K} (s : Part El X ψ) (f : L → K) (m) :
    s.code.val f m (δ := f) rfl = s.val f m rfl := X.ty.res_id _ _

theorem Part.val_cast {X : U.{u}.obj K} {ψ : Sieve K} (s : Part El X ψ) (f : L → K) (m)
    {Y : U.{u}.obj L} (k : Y = U.res f X) :
    s.val f m (δ := Y) k = cast (by rw [k]) (s.val f m rfl) := by subst k; rfl

/-- The type of a code has composition. -/
def El.fib : Fib El.{u} where
  comp := fun X χ e s Y k => cast (by rw [k]; rfl)
    (X.fib.comp id χ e s.code (δ := side (!e) id) rfl)
  ext := fun X χ e s Y k L f m Z l n => by
    subst k; cases l
    refine (X.fib.ext id χ e s.code rfl f m rfl rfl).trans ?_
    exact (s.code_val (side (!e) f) (.inl m)).trans (s.val_cast _ _ n).symm
  nat := fun X χ e s Y k L g X' l Z m n => by
    subst l; subst k; cases m
    refine X.fib.nat' _ g rfl rfl rfl (fun _ => Iff.rfl) fun f i j η a b => ?_
    cases a
    refine Eq.trans ?_ (s.code_val (up g ∘ f) j).symm
    refine (X.ty.res_id _ _).trans ((Part.code_val (s.pull (up g) rfl _ fun _ h => h) f i).trans ?_)
    exact s.val_cast (up g ∘ f) j _

theorem cl_El (X : U.{u}.obj K) : cl El.fib X = X :=
  FT.eq' (fun f a => a) (fun f => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun γ χ e s t h => by
    refine X.fib.congr _ (fun _ => Iff.rfl) fun f i j η a b => ?_
    cases a
    refine (h f i).trans (Eq.trans ?_ (X.ty.res_id _ _).symm)
    refine Eq.trans ?_ (Part.code_val (s.push (yo X)) f i).symm
    refine Eq.trans ?_ ((s.push (yo X)).val_cast f i (U.res_res γ f X).symm)
    exact (s.push_val (yo X) f i rfl _).symm

end ComputationalPaths.DependentPath.Corner
