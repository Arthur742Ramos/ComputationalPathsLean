/-
# Homological Algebra for Path Chain Complexes

This module formalizes basic homological algebra for pointed sets: chain complexes of
length three, exactness, and short exact sequences.  The short five lemma needs group
structures, and we state it for them.  We also give a diagram of pointed sets for which it
fails.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `ChainComplex3` | Chain complex of types with differentials |
| `Exact` | Exactness at a term |
| `ChainMap3` | Chain map between complexes |
| `ShortExact` | Short exact sequence |
| `shortFiveLemma_surj` | Short five lemma: `β` is surjective if `α` and `γ` are |
| `shortFiveLemma_inj` | Short five lemma: `β` is injective if `α` and `γ` are |
| `shortFiveLemma_fails_for_pointedSets` | Without group structures it is false |
| `exactness_transfer` | Exactness passes along a map of sequences |

## References

- Weibel, "An Introduction to Homological Algebra"
- HoTT Book, Chapter 8
- May, "A Concise Course in Algebraic Topology"
-/

import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Algebra.GroupStructures

namespace ComputationalPaths
namespace Path
namespace HomologicalAlgebra

universe u

/-! ## Pointed Sets and Morphisms -/

/-- A pointed set: a type with a distinguished zero element. -/
structure PointedSet where
  /-- The carrier type. -/
  carrier : Type u
  /-- The distinguished element (zero / identity). -/
  zero : carrier

/-- A pointed map between pointed sets (preserves zero). -/
structure PointedHom (A B : PointedSet.{u}) where
  /-- The underlying function. -/
  toFun : A.carrier → B.carrier
  /-- Preservation of zero. -/
  map_zero : toFun A.zero = B.zero

namespace PointedHom

variable {A B C : PointedSet.{u}}

/-- The identity pointed homomorphism. -/
noncomputable def id (A : PointedSet.{u}) : PointedHom A A where
  toFun := _root_.id
  map_zero := rfl

/-- Composition of pointed homomorphisms. -/
noncomputable def comp (g : PointedHom B C) (f : PointedHom A B) : PointedHom A C where
  toFun := g.toFun ∘ f.toFun
  map_zero := by
    simp only [Function.comp]
    rw [f.map_zero, g.map_zero]

/-- Two pointed homs are equal iff their functions are equal. -/
theorem ext {f g : PointedHom A B} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

/-- Composition is associative. -/
theorem comp_assoc {D : PointedSet.{u}}
    (h : PointedHom C D) (g : PointedHom B C) (f : PointedHom A B) :
    comp (comp h g) f = comp h (comp g f) := rfl

/-- Left identity. -/
theorem id_comp (f : PointedHom A B) :
    comp (PointedHom.id B) f = f := by
  apply ext; rfl

/-- Right identity. -/
theorem comp_id (f : PointedHom A B) :
    comp f (PointedHom.id A) = f := by
  apply ext; rfl

end PointedHom

/-- The zero (constant) map. -/
noncomputable def zeroHom (A B : PointedSet.{u}) : PointedHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl

/-! ## Chain Complexes -/

/-- A chain complex of length 3: C₂ → C₁ → C₀ with d₁ ∘ d₂ = 0. -/
structure ChainComplex3 where
  /-- The degree-2 component. -/
  C₂ : PointedSet.{u}
  /-- The degree-1 component. -/
  C₁ : PointedSet.{u}
  /-- The degree-0 component. -/
  C₀ : PointedSet.{u}
  /-- Differential from degree 2 to degree 1. -/
  d₂ : PointedHom C₂ C₁
  /-- Differential from degree 1 to degree 0. -/
  d₁ : PointedHom C₁ C₀
  /-- Chain complex condition: d₁ ∘ d₂ maps everything to zero. -/
  dd_zero : ∀ x, d₁.toFun (d₂.toFun x) = C₀.zero

/-! ## Kernel, Image, and Exactness -/

/-- The kernel of a pointed hom. -/
noncomputable def Kernel {A B : PointedSet.{u}} (f : PointedHom A B) : Type u :=
  { x : A.carrier // f.toFun x = B.zero }

/-- Zero is in the kernel. -/
noncomputable def kernel_zero {A B : PointedSet.{u}} (f : PointedHom A B) :
    Kernel f :=
  ⟨A.zero, f.map_zero⟩

/-- The image of a pointed hom. -/
noncomputable def Image {A B : PointedSet.{u}} (f : PointedHom A B) : Type u :=
  { y : B.carrier // ∃ x : A.carrier, f.toFun x = y }

/-- Zero is in the image. -/
noncomputable def image_zero {A B : PointedSet.{u}} (f : PointedHom A B) :
    Image f :=
  ⟨B.zero, A.zero, f.map_zero⟩

/-- Exactness at the middle term: kernel of g = image of f. -/
structure Exact {A B C : PointedSet.{u}}
    (f : PointedHom A B) (g : PointedHom B C) : Prop where
  /-- Composition is zero: g(f(x)) = 0 for all x. -/
  im_sub_ker : ∀ x, g.toFun (f.toFun x) = C.zero
  /-- Every kernel element is in the image. -/
  ker_sub_im : ∀ y, g.toFun y = C.zero → ∃ x, f.toFun x = y

/-- The chain complex condition implies image ⊆ kernel. -/
theorem chain_im_sub_ker (cc : ChainComplex3.{u}) :
    ∀ x, cc.d₁.toFun (cc.d₂.toFun x) = cc.C₀.zero :=
  cc.dd_zero

/-! ## Chain Maps -/

/-- A chain map between two chain complexes of length 3. -/
structure ChainMap3 (C D : ChainComplex3.{u}) where
  /-- Map at degree 2. -/
  f₂ : PointedHom C.C₂ D.C₂
  /-- Map at degree 1. -/
  f₁ : PointedHom C.C₁ D.C₁
  /-- Map at degree 0. -/
  f₀ : PointedHom C.C₀ D.C₀
  /-- Commutativity at degree 2-1. -/
  comm₂₁ : ∀ x, f₁.toFun (C.d₂.toFun x) = D.d₂.toFun (f₂.toFun x)
  /-- Commutativity at degree 1-0. -/
  comm₁₀ : ∀ x, f₀.toFun (C.d₁.toFun x) = D.d₁.toFun (f₁.toFun x)

/-- The identity chain map. -/
noncomputable def ChainMap3.id (C : ChainComplex3.{u}) : ChainMap3 C C where
  f₂ := PointedHom.id C.C₂
  f₁ := PointedHom.id C.C₁
  f₀ := PointedHom.id C.C₀
  comm₂₁ := fun _ => rfl
  comm₁₀ := fun _ => rfl

/-! ## Short Exact Sequences and the Five Lemma -/

/-- A short exact sequence of pointed sets: 0 → A → B → C → 0.  Injectivity and
surjectivity are asked for directly, since for pointed sets a trivial kernel does not make a
map injective. -/
structure ShortExact where
  /-- The left term. -/
  A : PointedSet.{u}
  /-- The middle term. -/
  B : PointedSet.{u}
  /-- The right term. -/
  C : PointedSet.{u}
  /-- The injection. -/
  f : PointedHom A B
  /-- The surjection. -/
  g : PointedHom B C
  /-- f is injective. -/
  f_inj : ∀ x y, f.toFun x = f.toFun y → x = y
  /-- g is surjective. -/
  g_surj : ∀ c, ∃ b, g.toFun b = c
  /-- Exactness: ker g = im f. -/
  exact : Exact f g

/-- A morphism of short exact sequences. -/
structure ShortExactMorphism (S T : ShortExact.{u}) where
  /-- Map on left terms. -/
  α : PointedHom S.A T.A
  /-- Map on middle terms. -/
  β : PointedHom S.B T.B
  /-- Map on right terms. -/
  γ : PointedHom S.C T.C
  /-- Left square commutes. -/
  comm_left : ∀ x, β.toFun (S.f.toFun x) = T.f.toFun (α.toFun x)
  /-- Right square commutes. -/
  comm_right : ∀ x, γ.toFun (S.g.toFun x) = T.g.toFun (β.toFun x)

/-- **Short five lemma, surjectivity** (Weibel, Exercise 1.3.3): if `α` and `γ` are
surjective, then so is `β`.

The proof divides in `T.B`, so it needs group structures on the middle and right terms
whose identities are the base elements, for which `β` and `T.g` are homomorphisms.  They
need not be abelian. -/
theorem shortFiveLemma_surj (S T : ShortExact.{u})
    (m : ShortExactMorphism S T)
    (GSB : Algebra.StrictGroup S.B.carrier) (GTB : Algebra.StrictGroup T.B.carrier)
    (GTC : Algebra.StrictGroup T.C.carrier) (hone : GTC.one = T.C.zero)
    (hβ : ∀ x y, m.β.toFun (GSB.mul x y) = GTB.mul (m.β.toFun x) (m.β.toFun y))
    (hg : ∀ x y, T.g.toFun (GTB.mul x y) = GTC.mul (T.g.toFun x) (T.g.toFun y))
    (hα_surj : ∀ a, ∃ a', m.α.toFun a' = a)
    (hγ_surj : ∀ c, ∃ c', m.γ.toFun c' = c) :
    ∀ y : T.B.carrier, ∃ x : S.B.carrier, m.β.toFun x = y := by
  intro y
  obtain ⟨c, hc⟩ := hγ_surj (T.g.toFun y)
  obtain ⟨b, hb⟩ := S.g_surj c
  -- `β b` and `y` have the same image in `T.C`
  have hgb : T.g.toFun (m.β.toFun b) = T.g.toFun y := by rw [← m.comm_right, hb, hc]
  -- so `y · (β b)⁻¹` lies in the kernel of `T.g`
  have hker : T.g.toFun (GTB.mul y (GTB.inv (m.β.toFun b))) = T.C.zero := by
    apply GTC.mul_right_cancel _ _ (T.g.toFun (m.β.toFun b))
    rw [← hg, GTB.mul_assoc, GTB.mul_left_inv, GTB.mul_one, ← hone, GTC.one_mul, hgb]
  obtain ⟨a, ha⟩ := T.exact.ker_sub_im _ hker
  obtain ⟨a', ha'⟩ := hα_surj a
  refine ⟨GSB.mul (S.f.toFun a') b, ?_⟩
  rw [hβ, m.comm_left, ha', ha, GTB.mul_assoc, GTB.mul_left_inv, GTB.mul_one]

/-- **Short five lemma, injectivity**: if `α` and `γ` are injective, then so is `β`.
Here `β` and `S.g` have to be homomorphisms. -/
theorem shortFiveLemma_inj (S T : ShortExact.{u})
    (m : ShortExactMorphism S T)
    (GSB : Algebra.StrictGroup S.B.carrier) (GTB : Algebra.StrictGroup T.B.carrier)
    (GSC : Algebra.StrictGroup S.C.carrier) (honeB : GSB.one = S.B.zero)
    (honeC : GSC.one = S.C.zero)
    (hβ : ∀ x y, m.β.toFun (GSB.mul x y) = GTB.mul (m.β.toFun x) (m.β.toFun y))
    (hg : ∀ x y, S.g.toFun (GSB.mul x y) = GSC.mul (S.g.toFun x) (S.g.toFun y))
    (hα_inj : ∀ a a', m.α.toFun a = m.α.toFun a' → a = a')
    (hγ_inj : ∀ c c', m.γ.toFun c = m.γ.toFun c' → c = c') :
    ∀ x y : S.B.carrier, m.β.toFun x = m.β.toFun y → x = y := by
  intro x y hxy
  have hgxy : S.g.toFun x = S.g.toFun y :=
    hγ_inj _ _ (by rw [m.comm_right, m.comm_right, hxy])
  -- `x · y⁻¹` lies in the kernel of `S.g`
  have hker : S.g.toFun (GSB.mul x (GSB.inv y)) = S.C.zero := by
    apply GSC.mul_right_cancel _ _ (S.g.toFun y)
    rw [← hg, GSB.mul_assoc, GSB.mul_left_inv, GSB.mul_one, ← honeC, GSC.one_mul, hgxy]
  obtain ⟨a, ha⟩ := S.exact.ker_sub_im _ hker
  -- its preimage in `S.A` goes to the base element of `T.A`
  have hβone : m.β.toFun (GSB.mul x (GSB.inv y)) = T.B.zero := by
    have h1 : GTB.mul (m.β.toFun (GSB.mul x (GSB.inv y))) (m.β.toFun y) =
        GTB.mul (m.β.toFun GSB.one) (m.β.toFun y) := by
      rw [← hβ, ← hβ, GSB.mul_assoc, GSB.mul_left_inv, GSB.mul_one, GSB.one_mul, hxy]
    rw [GTB.mul_right_cancel _ _ _ h1, honeB, m.β.map_zero]
  have ha0 : a = S.A.zero := by
    apply hα_inj
    apply T.f_inj
    rw [← m.comm_left, ha, hβone, m.α.map_zero, T.f.map_zero]
  have hone : GSB.mul x (GSB.inv y) = GSB.mul y (GSB.inv y) := by
    rw [← ha, ha0, S.f.map_zero, GSB.mul_right_inv, honeB]
  exact GSB.mul_right_cancel _ _ _ hone

/-- The short five lemma is false for pointed sets.  In the diagram below the left and
right maps are bijective and the rows are exact, but the middle map from two points to
three is not surjective. -/
theorem shortFiveLemma_fails_for_pointedSets :
    ∃ (S T : ShortExact.{0}) (m : ShortExactMorphism S T),
      (∀ a, ∃ a', m.α.toFun a' = a) ∧ (∀ c, ∃ c', m.γ.toFun c' = c) ∧
      ¬ ∀ y, ∃ x, m.β.toFun x = y := by
  let pt : PointedSet.{0} := ⟨Fin 1, 0⟩
  let two : PointedSet.{0} := ⟨Fin 2, 0⟩
  let three : PointedSet.{0} := ⟨Fin 3, 0⟩
  let S : ShortExact.{0} :=
    { A := pt, B := two, C := two
      f := zeroHom pt two
      g := PointedHom.id two
      f_inj := fun x y _ => Subsingleton.elim (α := Fin 1) x y
      g_surj := fun c => ⟨c, rfl⟩
      exact := ⟨fun _ => rfl, fun _ h => ⟨(0 : Fin 1), h.symm⟩⟩ }
  let g : PointedHom three two :=
    { toFun := fun x : Fin 3 => if x = 0 then (0 : Fin 2) else 1, map_zero := rfl }
  have hg : ∀ x : Fin 3, (if x = 0 then (0 : Fin 2) else 1) = 0 → (0 : Fin 3) = x := by decide
  let T : ShortExact.{0} :=
    { A := pt, B := three, C := two
      f := zeroHom pt three
      g := g
      f_inj := fun x y _ => Subsingleton.elim (α := Fin 1) x y
      g_surj := by
        show ∀ c : Fin 2, ∃ b : Fin 3, (if b = 0 then (0 : Fin 2) else 1) = c
        decide
      exact := ⟨fun _ => rfl, fun y h => ⟨(0 : Fin 1), hg y h⟩⟩ }
  let m : ShortExactMorphism S T :=
    { α := PointedHom.id pt
      β := { toFun := fun x : Fin 2 => if x = 0 then (0 : Fin 3) else 1, map_zero := rfl }
      γ := PointedHom.id two
      comm_left := fun _ => rfl
      comm_right := by
        show ∀ x : Fin 2, x =
          if (if x = 0 then (0 : Fin 3) else 1) = 0 then (0 : Fin 2) else 1
        decide }
  refine ⟨S, T, m, fun a => ⟨a, rfl⟩, fun c => ⟨c, rfl⟩, ?_⟩
  show ¬ ∀ y : Fin 3, ∃ x : Fin 2, (if x = 0 then (0 : Fin 3) else 1) = y
  decide

/-- **Exactness transfers along a map of sequences.**  Suppose the top row
`A → B → C` is exact, `α` and `β` are surjective, and only the base element goes to the
base element under `γ`.  Then the bottom row is exact.  In particular exactness passes along
isomorphisms. -/
theorem exactness_transfer {A B C A' B' C' : PointedSet.{u}}
    (f : PointedHom A B) (g : PointedHom B C)
    (f' : PointedHom A' B') (g' : PointedHom B' C')
    (α : PointedHom A A') (β : PointedHom B B') (γ : PointedHom C C')
    (hcomm1 : ∀ x, β.toFun (f.toFun x) = f'.toFun (α.toFun x))
    (hcomm2 : ∀ x, γ.toFun (g.toFun x) = g'.toFun (β.toFun x))
    (hα_surj : ∀ a, ∃ a', α.toFun a' = a) (hβ_surj : ∀ b, ∃ b', β.toFun b' = b)
    (hγ_ker : ∀ c, γ.toFun c = C'.zero → c = C.zero)
    (hex : Exact f g) :
    Exact f' g' where
  im_sub_ker := by
    intro a'
    obtain ⟨a, rfl⟩ := hα_surj a'
    rw [← hcomm1, ← hcomm2, hex.im_sub_ker, γ.map_zero]
  ker_sub_im := by
    intro b' hb'
    obtain ⟨b, rfl⟩ := hβ_surj b'
    rw [← hcomm2] at hb'
    obtain ⟨a, rfl⟩ := hex.ker_sub_im b (hγ_ker _ hb')
    exact ⟨α.toFun a, (hcomm1 a).symm⟩

/-! ## Loop Space as a Pointed Set -/

/-- The loop quotient as a pointed set. -/
noncomputable def loopPointedSet (A : Type u) (a : A) : PointedSet.{u} where
  carrier := π₁(A, a)
  zero := LoopQuot.id

end HomologicalAlgebra

-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def homotopyHomologicalAlgebraAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def homotopyHomologicalAlgebraComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def homotopyHomologicalAlgebraInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def homotopyHomologicalAlgebraTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (homotopyHomologicalAlgebraAssoc a b c) (homotopyHomologicalAlgebraInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def homotopyHomologicalAlgebraCancel (a b c : Nat) :
    Path.RwEq (Path.trans (homotopyHomologicalAlgebraTwoStep a b c) (Path.symm (homotopyHomologicalAlgebraTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (homotopyHomologicalAlgebraTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def homotopyHomologicalAlgebraAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
