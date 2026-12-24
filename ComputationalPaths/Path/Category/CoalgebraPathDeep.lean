/-
  CoalgebraPathDeep.lean
  Coalgebras and comonads via computational paths

  * Coalgebras of a functor, their homomorphisms, and final coalgebras.
    Lambek's lemma: the structure map of a final coalgebra has a two-sided
    inverse.
  * Streams are the final coalgebra of `X ↦ A × X`, and bisimilar streams are
    equal.
  * Comonads, their coalgebras and the cofree coalgebra, and the composition law
    of `extend`. The example is streams with head and all tails.
-/

import ComputationalPaths.Path.Basic

/-!
# Coalgebras and comonads on types

- `FCoalgebra`, `CoalgHom` and `FinalCoalgebra` for an `EndoFunctor`; `lambek` shows that
  the structure map of a given final coalgebra is invertible.
- `streamFinal`: streams are a final coalgebra of `X ↦ A × X`; `stream_coinduction`:
  bisimilar streams are equal.
- `Comonad` with `comonad_extend_extend`, `ComonadCoalgebra` and `cofreeCoalgebra` (no
  universal property is proved for it), and the example `streamComonad`.
-/

namespace ComputationalPaths
namespace CoalgebraPathDeep

open Path

universe u

-- ========================================================================
-- Section 1: Coalgebras of a functor
-- ========================================================================

/-- The action of a type constructor on functions, with the functor laws. -/
structure EndoFunctor (F : Type u → Type u) where
  map : {A B : Type u} → (A → B) → F A → F B
  map_id : {A : Type u} → (x : F A) → Path (map (fun a : A => a) x) x
  map_comp : {A B C : Type u} → (f : A → B) → (g : B → C) → (x : F A) →
    Path (map (fun a => g (f a)) x) (map g (map f x))

/-- A coalgebra: a carrier with a structure map `A → F A`. -/
structure FCoalgebra (F : Type u → Type u) where
  carrier : Type u
  struct : carrier → F carrier

variable {F : Type u → Type u} {Φ : EndoFunctor F}

/-- A coalgebra homomorphism. The square is an equation, so that a
homomorphism is determined by its function. -/
structure CoalgHom (Φ : EndoFunctor F) (A B : FCoalgebra F) where
  morphism : A.carrier → B.carrier
  commutes : ∀ a : A.carrier, Φ.map morphism (A.struct a) = B.struct (morphism a)

@[ext] theorem CoalgHom.ext {A B : FCoalgebra F} {f g : CoalgHom Φ A B}
    (h : f.morphism = g.morphism) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity homomorphism. -/
noncomputable def coalg_id_hom (Φ : EndoFunctor F) (A : FCoalgebra F) :
    CoalgHom Φ A A where
  morphism a := a
  commutes a := (Φ.map_id (A.struct a)).toEq

/-- Composition of homomorphisms. -/
noncomputable def coalg_comp {A B C : FCoalgebra F}
    (g : CoalgHom Φ B C) (f : CoalgHom Φ A B) : CoalgHom Φ A C where
  morphism a := g.morphism (f.morphism a)
  commutes a := by
    rw [(Φ.map_comp f.morphism g.morphism (A.struct a)).toEq, f.commutes, g.commutes]

-- ========================================================================
-- Section 2: Final coalgebras and Lambek's lemma
-- ========================================================================

/-- Fixed point witness: `F X ≅ X`. -/
structure CoalgFixedPoint (F : Type u → Type u) where
  fixType : Type u
  unfold : fixType → F fixType
  fold : F fixType → fixType
  unfold_fold : (fx : F fixType) → Path (unfold (fold fx)) fx
  fold_unfold : (x : fixType) → Path (fold (unfold x)) x

/-- A final coalgebra: every coalgebra has exactly one homomorphism into it. -/
structure FinalCoalgebra (Φ : EndoFunctor F) extends FCoalgebra F where
  ana : (other : FCoalgebra F) → CoalgHom Φ other toFCoalgebra
  unique : (other : FCoalgebra F) → (h : CoalgHom Φ other toFCoalgebra) →
    Path h (ana other)

/-- The anamorphism of a coalgebra: its unique homomorphism into the final one. -/
noncomputable def Anamorphism (FC : FinalCoalgebra Φ) (A : FCoalgebra F) :
    CoalgHom Φ A FC.toFCoalgebra :=
  FC.ana A

/-- Lambek's lemma: the structure map of a final coalgebra has a two-sided
inverse, namely the anamorphism of `(F C, map struct)`. -/
noncomputable def lambek (FC : FinalCoalgebra Φ) : CoalgFixedPoint F :=
  let lifted : FCoalgebra F := ⟨F FC.carrier, Φ.map FC.struct⟩
  let back := Anamorphism FC lifted
  let structHom : CoalgHom Φ FC.toFCoalgebra lifted := ⟨FC.struct, fun _ => rfl⟩
  have left : ∀ x, back.morphism (FC.struct x) = x := fun x => by
    have h : coalg_comp back structHom = coalg_id_hom Φ FC.toFCoalgebra :=
      (FC.unique _ (coalg_comp back structHom)).toEq.trans
        (FC.unique _ (coalg_id_hom Φ FC.toFCoalgebra)).toEq.symm
    exact _root_.congrArg (fun k => k.morphism x) h
  { fixType := FC.carrier
    unfold := FC.struct
    fold := back.morphism
    fold_unfold := fun x => Path.stepChain (left x)
    unfold_fold := fun fx => Path.stepChain <| by
      have square : Φ.map back.morphism (Φ.map FC.struct fx) =
          FC.struct (back.morphism fx) := back.commutes fx
      rw [← square, ← (Φ.map_comp FC.struct back.morphism fx).toEq,
        show (fun a => back.morphism (FC.struct a)) = (fun a => a) from funext left]
      exact (Φ.map_id fx).toEq }

-- ========================================================================
-- Section 3: Streams are the final coalgebra of `X ↦ A × X`
-- ========================================================================

/-- An infinite stream, given by its entries -/
structure StreamState (A : Type u) where
  get : Nat → A

/-- First entry of a stream -/
def StreamState.headVal {A : Type u} (s : StreamState A) : A := s.get 0

/-- The stream without its first entry -/
def StreamState.next {A : Type u} (s : StreamState A) : StreamState A :=
  ⟨fun n => s.get (n + 1)⟩

/-- State reached after `n` transitions of a coalgebra -/
def stream_state {S : Type u} (tail : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => stream_state tail n (tail s)

/-- The stream of observations of a coalgebra with observation `head` and
transition `tail` -/
def stream_unfold {A S : Type u} (head : S → A) (tail : S → S) (s : S) : StreamState A :=
  ⟨fun n => head (stream_state tail n s)⟩

/-- Streams are the final coalgebra: `stream_unfold` is the only map that commutes
with both observations. -/
theorem stream_unfold_unique {A S : Type u} (head : S → A) (tail : S → S)
    (f : S → StreamState A) :
    ((∀ s, (f s).headVal = head s) ∧ ∀ s, (f s).next = f (tail s)) ↔
      f = stream_unfold head tail := by
  constructor
  · rintro ⟨hh, ht⟩
    have key : ∀ n s, (f s).get n = head (stream_state tail n s) := by
      intro n
      induction n with
      | zero => exact hh
      | succ n ih =>
        intro s
        have h := _root_.congrArg (fun t => t.get n) (ht s)
        exact h.trans (ih (tail s))
    funext s
    exact _root_.congrArg StreamState.mk (funext fun n => key n s)
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The head does not determine a stream. -/
theorem stream_head_not_injective :
    ∃ s t : StreamState Nat, s.headVal = t.headVal ∧ s ≠ t := by
  refine ⟨⟨fun _ => 0⟩, ⟨fun n => n⟩, rfl, fun h => ?_⟩
  have := _root_.congrArg (fun s => s.get 1) h
  exact absurd this (by decide)

/-- The functor `X ↦ A × X`. -/
noncomputable def prodFunctor (A : Type u) : EndoFunctor (fun X : Type u => A × X) where
  map f p := (p.1, f p.2)
  map_id p := Path.refl p
  map_comp _ _ _ := Path.refl _

/-- Streams with `s ↦ (head s, tail s)` are a final coalgebra. -/
noncomputable def streamFinal (A : Type u) : FinalCoalgebra (prodFunctor A) where
  carrier := StreamState A
  struct s := (s.headVal, s.next)
  ana other :=
    { morphism := stream_unfold (fun s => (other.struct s).1) (fun s => (other.struct s).2)
      commutes := fun s => by
        have h := (stream_unfold_unique (fun s => (other.struct s).1)
          (fun s => (other.struct s).2) _).mpr rfl
        exact Prod.ext (h.1 s).symm (h.2 s).symm }
  unique other h := Path.stepChain <| CoalgHom.ext <|
    (stream_unfold_unique _ _ h.morphism).mp
      ⟨fun s => (_root_.congrArg Prod.fst (h.commutes s)).symm,
        fun s => (_root_.congrArg Prod.snd (h.commutes s)).symm⟩

/-- A bisimulation on streams: related streams have equal heads and related
tails. -/
structure StreamBisimulation (A : Type u) where
  rel : StreamState A → StreamState A → Prop
  head : ∀ s t, rel s t → Path s.headVal t.headVal
  next : ∀ s t, rel s t → rel s.next t.next

/-- Coinduction: bisimilar streams are equal. -/
noncomputable def stream_coinduction {A : Type u} (R : StreamBisimulation A)
    (s t : StreamState A) (h : R.rel s t) : Path s t :=
  Path.stepChain <| by
    have key : ∀ n s t, R.rel s t → s.get n = t.get n := by
      intro n
      induction n with
      | zero => exact fun s t h => (R.head s t h).toEq
      | succ n ih => exact fun s t h => ih s.next t.next (R.next s t h)
    exact _root_.congrArg StreamState.mk (funext fun n => key n s t h)

-- ========================================================================
-- Section 4: Comonads
-- ========================================================================

/-- A comonad: a functor with a natural counit and comultiplication. -/
structure Comonad (W : Type u → Type u) extends EndoFunctor W where
  counit : {A : Type u} → W A → A
  comult : {A : Type u} → W A → W (W A)
  counit_natural : {A B : Type u} → (f : A → B) → (wa : W A) →
    Path (counit (map f wa)) (f (counit wa))
  comult_natural : {A B : Type u} → (f : A → B) → (wa : W A) →
    Path (comult (map f wa)) (map (map f) (comult wa))
  counit_left : {A : Type u} → (wa : W A) →
    Path (map counit (comult wa)) wa
  counit_right : {A : Type u} → (wa : W A) →
    Path (counit (comult wa)) wa
  coassoc : {A : Type u} → (wa : W A) →
    Path (comult (comult wa)) (map comult (comult wa))

variable {W : Type u → Type u}

/-- Extension of `f : W A → B` to `W A → W B`. -/
noncomputable def comonad_extend (CM : Comonad W) {A B : Type u}
    (f : W A → B) (wa : W A) : W B :=
  CM.map f (CM.comult wa)

/-- Extending the counit does nothing. -/
noncomputable def comonad_extend_counit (CM : Comonad W) {A : Type u} (wa : W A) :
    Path (comonad_extend CM CM.counit wa) wa :=
  CM.counit_left wa

/-- Two extensions in a row are one. -/
noncomputable def comonad_extend_extend (CM : Comonad W) {A B C : Type u}
    (f : W A → B) (g : W B → C) (wa : W A) :
    Path (comonad_extend CM g (comonad_extend CM f wa))
      (comonad_extend CM (fun x => g (comonad_extend CM f x)) wa) :=
  Path.trans (Path.congrArg (CM.map g) (CM.comult_natural f (CM.comult wa)))
    (Path.trans (Path.congrArg (fun x => CM.map g (CM.map (CM.map f) x)) (CM.coassoc wa))
      (Path.trans (Path.congrArg (CM.map g)
          (Path.symm (CM.map_comp CM.comult (CM.map f) (CM.comult wa))))
        (Path.symm (CM.map_comp (comonad_extend CM f) g (CM.comult wa)))))

-- ========================================================================
-- Section 5: Comonad coalgebras
-- ========================================================================

/-- A coalgebra over a comonad. -/
structure ComonadCoalgebra (CM : Comonad W) where
  carrier : Type u
  coaction : carrier → W carrier
  counit_law : (a : carrier) → Path (CM.counit (coaction a)) a
  comult_law : (a : carrier) →
    Path (CM.comult (coaction a)) (CM.map coaction (coaction a))

/-- A morphism of comonad coalgebras. -/
structure ComonadCoalgMorphism (CM : Comonad W) (A B : ComonadCoalgebra CM) where
  morph : A.carrier → B.carrier
  compat : (a : A.carrier) →
    Path (CM.map morph (A.coaction a)) (B.coaction (morph a))

/-- The identity morphism. -/
noncomputable def comonad_coalg_id (CM : Comonad W) (CA : ComonadCoalgebra CM) :
    ComonadCoalgMorphism CM CA CA where
  morph a := a
  compat a := CM.map_id (CA.coaction a)

/-- The composite of two morphisms. -/
noncomputable def comonad_coalg_comp {CM : Comonad W} {A B C : ComonadCoalgebra CM}
    (g : ComonadCoalgMorphism CM B C) (f : ComonadCoalgMorphism CM A B) :
    ComonadCoalgMorphism CM A C where
  morph a := g.morph (f.morph a)
  compat a :=
    Path.trans (CM.map_comp f.morph g.morph (A.coaction a))
      (Path.trans (Path.congrArg (CM.map g.morph) (f.compat a))
        (g.compat (f.morph a)))

/-- The cofree coalgebra on `A`: its laws are `counit_right` and `coassoc`. -/
noncomputable def cofreeCoalgebra (CM : Comonad W) (A : Type u) :
    ComonadCoalgebra CM where
  carrier := W A
  coaction := CM.comult
  counit_law := CM.counit_right
  comult_law := CM.coassoc

-- ========================================================================
-- Section 6: Example, streams with head and all tails
-- ========================================================================

/-- The stream without its first `n` entries. -/
def StreamState.drop {A : Type u} (n : Nat) (s : StreamState A) : StreamState A :=
  ⟨fun m => s.get (n + m)⟩

/-- Streams form a comonad: the counit is the head and comultiplication lists
all tails. -/
noncomputable def streamComonad : Comonad StreamState where
  map f s := ⟨fun n => f (s.get n)⟩
  map_id s := Path.refl s
  map_comp _ _ _ := Path.refl _
  counit s := s.headVal
  comult s := ⟨fun n => s.drop n⟩
  counit_natural _ _ := Path.refl _
  comult_natural _ _ := Path.refl _
  counit_left s := Path.refl s
  counit_right s := Path.stepChain <|
    _root_.congrArg StreamState.mk (funext fun m => _root_.congrArg s.get (Nat.zero_add m))
  coassoc s := Path.stepChain <|
    _root_.congrArg StreamState.mk (funext fun n =>
      _root_.congrArg StreamState.mk (funext fun m =>
        _root_.congrArg StreamState.mk (funext fun k =>
          _root_.congrArg s.get (Nat.add_assoc n m k))))

end CoalgebraPathDeep
end ComputationalPaths
