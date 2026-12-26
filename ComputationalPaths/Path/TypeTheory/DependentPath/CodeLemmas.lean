/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeSteps
import ComputationalPaths.Path.TypeTheory.DependentPath.FunctionFill
import ComputationalPaths.Path.TypeTheory.DependentPath.NumberSteps
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseSteps

/-!
# Every good code is nice

The right values of a term, for a good code, behave like points of a fibration: they can be glued,
extended by constant data, and lifted along a path, in exactly one way.  The statements are listed
in `Below`, and here they are proved for all good codes.

The codes of the second component of a pair and of the values of a function are not parts of the
code, and they depend on values.  So the proof is by induction on the number of type formers
(`Exp.rank`), for all statements at once.  The steps are in `CodeSteps.lean` for points, families,
pairs and paths, in `UniverseSteps.lean` for the universe, and in the files on functions
(`FunctionCovers.lean`, `FunctionLift.lean`, `FunctionFill.lean`).

* `below`: the statements hold for all good codes of rank below `n`.
* `Code.Good.nice`: every good code is nice.
* `Code.Good.lift`, `Code.Good.lift_unique`, `Code.Good.mv_exists`, `Code.Good.mv_unique`: the
  statements that are used most.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

section Parts

variable {n : Nat} (N : Below S n) {A : Code c} {B₀ : Ty S}
  {B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c'}
include N

theorem Below.nice_sig (hT : (Code.sig A B₀ B).Good) (hn : (Code.sig A B₀ B).ty.rank < n + 1) :
    A.Nice ∧ ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice := by
  have hn : A.ty.rank + B₀.rank + 1 < n + 1 := hn
  refine ⟨⟨hT.1, n, N, by omega⟩, fun c' ρ t x hx => ?_⟩
  obtain ⟨g, e, -⟩ := hT.2 _ _ _ _ hx
  exact ⟨g, n, N, by rw [e, Exp.rank_subst]; omega⟩

theorem Below.nice_pi (hT : (Code.pi A B₀ B).Good) (hn : (Code.pi A B₀ B).ty.rank < n + 1) :
    A.Nice ∧ ∀ c' ρ t x, A.Rt c' ρ t x → (B c' ρ t x).Nice := by
  have hn : A.ty.rank + B₀.rank + 1 < n + 1 := hn
  refine ⟨⟨hT.1, n, N, by omega⟩, fun c' ρ t x hx => ?_⟩
  obtain ⟨g, e, -⟩ := hT.2 _ _ _ _ hx
  exact ⟨g, n, N, by rw [e, Exp.rank_subst]; omega⟩

theorem Below.nice_id {a b : Tm S} {v w : Value c} (hT : (Code.id A a b v w).Good)
    (hn : (Code.id A a b v w).ty.rank < n + 1) : A.Nice := by
  have hn : A.ty.rank + 1 < n + 1 := hn
  exact ⟨hT.1, n, N, by omega⟩

end Parts

/-- **The statements hold for all good codes of rank below `n`.** -/
theorem below (S : Families.{u} X.graph) : ∀ n, Below S n
  | 0 => by constructor <;> intros <;> exact absurd ‹_› (Nat.not_lt_zero _)
  | n + 1 => by
      have N := below S n
      constructor
      · intro c T hT hn
        cases T with
        | base => exact Code.combExt_base
        | fam F a => exact Code.combExt_fam
        | sig A B₀ B => obtain ⟨hA, hB⟩ := N.nice_sig hT hn; exact Code.combExt_sig hA hB
        | pi A B₀ B => obtain ⟨hA, hB⟩ := N.nice_pi hT hn; exact Code.combExt_pi hA hB
        | id A a b v w => exact Code.combExt_id hT (N.nice_id hT hn)
        | univ => exact Code.combExt_univ
        | el C => exact Code.combExt_el
        | nat => exact Code.combExt_nat
      · intro c T hT hn
        cases T with
        | base => exact Code.comb_base
        | fam F a => exact Code.comb_fam
        | sig A B₀ B => obtain ⟨hA, hB⟩ := N.nice_sig hT hn; exact Code.comb_sig hT hA hB
        | pi A B₀ B => obtain ⟨hA, hB⟩ := N.nice_pi hT hn; exact Code.comb_pi hT hA hB
        | id A a b v w => exact Code.comb_id hT (N.nice_id hT hn)
        | univ => exact Code.comb_univ
        | el C => exact Code.comb_el
        | nat => exact Code.comb_nat
      · intro c T hT hn
        cases T with
        | base => exact Code.ext_base
        | fam F a => exact Code.ext_fam
        | sig A B₀ B => obtain ⟨hA, hB⟩ := N.nice_sig hT hn; exact Code.ext_sig hT hA hB
        | pi A B₀ B => obtain ⟨hA, hB⟩ := N.nice_pi hT hn; exact Code.ext_pi hT hA hB
        | id A a b v w => exact Code.ext_id hT (N.nice_id hT hn)
        | univ => exact Code.ext_univ
        | el C => exact Code.ext_el
        | nat => exact Code.ext_nat
      · intro c T hT hn
        cases T with
        | base => exact Code.extUnique_base
        | fam F a => exact Code.extUnique_fam
        | sig A B₀ B => obtain ⟨hA, hB⟩ := N.nice_sig hT hn; exact Code.extUnique_sig hA hB
        | pi A B₀ B => obtain ⟨hA, hB⟩ := N.nice_pi hT hn; exact Code.extUnique_pi hA hB
        | id A a b v w => exact Code.extUnique_id hT (N.nice_id hT hn)
        | univ => exact Code.extUnique_univ
        | el C => exact Code.extUnique_el
        | nat => exact Code.extUnique_nat
      · intro c _ _ _ _ h hp T hT hn
        cases T with
        | base => exact Code.pathExt_base
        | fam F a => exact Code.pathExt_fam
        | sig A B₀ B => obtain ⟨hA, hB⟩ := N.nice_sig hT hn; exact Code.pathExt_sig hA hB
        | pi A B₀ B => obtain ⟨hA, hB⟩ := N.nice_pi hT hn; exact Code.pathExt_pi hT hA hB
        | id A a b v w => exact Code.pathExt_id (N.nice_id hT hn)
        | univ => exact Code.pathExt_univ
        | el C => exact Code.pathExt_el
        | nat => exact Code.pathExt_nat
      · intro c _ _ _ _ h hp T hT hn
        cases T with
        | base => exact Code.full_base
        | fam F a => exact Code.full_fam
        | sig A B₀ B => obtain ⟨hA, hB⟩ := N.nice_sig hT hn; exact Code.full_sig hT hA hB
        | pi A B₀ B => obtain ⟨hA, hB⟩ := N.nice_pi hT hn; exact Code.full_pi hT hA hB
        | id A a b v w => exact Code.full_id hT (N.nice_id hT hn)
        | univ => exact Code.full_univ
        | el C => exact Code.full_el
        | nat => exact Code.full_nat
      · intro c _ _ _ _ h hp T hT hn
        cases T with
        | base => exact Code.lift_base
        | fam F a => exact Code.lift_fam
        | sig A B₀ B => obtain ⟨hA, hB⟩ := N.nice_sig hT hn; exact Code.lift_sig hT hA hB
        | pi A B₀ B => obtain ⟨hA, hB⟩ := N.nice_pi hT hn; exact Code.liftStep_pi hT hA hB
        | id A a b v w => exact Code.lift_id hT (N.nice_id hT hn)
        | univ => exact Code.lift_univ
        | el C => exact Code.lift_el
        | nat => exact Code.lift_nat
      · intro c _ _ _ _ h hp T hT hn
        cases T with
        | base => exact Code.unique_base
        | fam F a => exact Code.unique_fam
        | sig A B₀ B => obtain ⟨hA, hB⟩ := N.nice_sig hT hn; exact Code.unique_sig hA hB
        | pi A B₀ B => exact Code.unique_pi
        | id A a b v w => exact Code.unique_id hT (N.nice_id hT hn)
        | univ => exact Code.unique_univ
        | el C => exact Code.unique_el
        | nat => exact Code.unique_nat

namespace Code.Good

/-- **Every good code is nice.** -/
theorem nice {T : Code c} (hT : T.Good) : T.Nice := ⟨hT, _, below S _, Nat.lt_succ_self _⟩

/-- Statements about nice codes apply to good codes. -/
instance {T : Code c} : Coe T.Good T.Nice := ⟨nice⟩

/-- A right value moves along a path. -/
theorem mv_exists {T : Code c} (hT : T.Good) {a b q : Tm S} {x : Value c}
    (hq : c.world.Has q (.id T.ty a b)) (hx : T.Rt c (.id c) a x) :
    ∃ y, T.Mv a b q x y ∧ T.Rt c (.id c) b y := hT.nice.mv_exists hq hx

/-- The moved value is unique. -/
theorem mv_unique {T : Code c} (hT : T.Good) {a b q : Tm S} {x y y' : Value c}
    (H : T.Mv a b q x y) (H' : T.Mv a b q x y') : y = y' := hT.nice.mv_unique H H'

/-- A right value on one side extends to both sides by constant data. -/
theorem ext {T : Code c.sq} (hT : T.Good) : T.Ext := hT.nice.ext

/-- The extension is unique. -/
theorem ext_unique {T : Code c.sq} (hT : T.Good) : T.ExtUnique := hT.nice.ext_unique

section Move

variable {T : Code c} (hT : T.Good) {a b q : Tm S} {x : Value c}
  (hq : c.world.Has q (.id T.ty a b)) (hx : T.Rt c (.id c) a x)
include hT hq hx

theorem move_spec : T.Mv a b q x (T.move a b q x) := hT.nice.move_spec hq hx

/-- The moved value is right. -/
theorem move_right : T.Rt c (.id c) b (T.move a b q x) := hT.nice.move_right hq hx

/-- Moving commutes with restriction. -/
theorem move_res (ρ : Map c' c) : (T.res ρ).move (a.subst ρ.sub) (b.subst ρ.sub) (q.subst ρ.sub)
    (x.res ρ) = (T.move a b q x).res ρ := hT.nice.move_res hq hx ρ

theorem move_res_var {ρ : Map c' c} (e : ρ.sub = .var) :
    (T.res ρ).move a b q (x.res ρ) = (T.move a b q x).res ρ := hT.nice.move_res_var hq hx e

omit hx in
/-- The sides of a moved link are the moved sides. -/
theorem move_side {z : Value c.sq} (hz : (T.res c.pr).Rt _ (.id _) a z) (e : Bool) :
    ((T.res c.pr).move a b q z).res (c.side e) = T.move a b q (z.res (c.side e)) :=
  hT.nice.move_side hq hz e

end Move

section Path

variable {A : Ty S} {a b p : Tm S} (h : c.world.Has a A) (hp : c.world.Has p (.id A a b))
  {T : Code (c.path h)}

/-- **A right value at the end of a path lifts to the path.** -/
theorem lift (hT : T.Good) : T.Lift h hp := hT.nice.lift h hp

/-- **The lift is unique.** -/
theorem lift_unique (hT : T.Good) : T.Unique h hp := hT.nice.lift_unique h hp

end Path

end Code.Good

end ComputationalPaths.DependentPath
