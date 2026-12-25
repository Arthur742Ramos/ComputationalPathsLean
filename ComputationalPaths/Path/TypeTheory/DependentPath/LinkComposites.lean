/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeLemmas

/-!
# Composites of links between the sides of a code

The composite of two links depends on the code of their values.  Two cases occur.

* `Code.compBits E i j k`: for a code `E` over two copies of the corners, the composite of a link
  from the side `i` to the side `j` and one from `j` to `k`.
* `Code.link T`: the composite of links between values of one code `T`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-- The composite of a link from the side `i` to the side `j` and a link from `j` to `k`. -/
noncomputable def Code.compBits (E : Code c.sq) (i j k : Bool) (t : Tm S) (x y : Value c.sq) :
    Value c.sq := (E.res (c.bits₃ i j k)).comp t x y

/-- The composite of two links between values of the code `T`. -/
noncomputable def Code.link (T : Code c) (t : Tm S) (x y : Value c.sq) : Value c.sq :=
  (T.res c.pr₃).comp t x y

namespace Code.Good

section Bits

variable {E : Code c.sq} (hE : E.Good) {i j k : Bool} {t : Tm S} {x y : Value c.sq}
  (hx : (E.res (c.bits i j)).Rt _ (.id _) t x) (hy : (E.res (c.bits j k)).Rt _ (.id _) t y)
  (h : x.res (c.side true) = y.res (c.side false))
include hE hx hy h

/-- The composite is right. -/
theorem compBits_right : (E.res (c.bits i k)).Rt _ (.id _) t (E.compBits i j k t x y) :=
  ((hE.res _).nice.comp_right (hx.cast (bits₃_fst E i j k)) (hy.cast (bits₃_snd E i j k)) h).cast
    (bits₃_out E i j k).symm

theorem compBits_start : (E.compBits i j k t x y).res (c.side false) = x.res (c.side false) :=
  (hE.res _).nice.comp_start (hx.cast (bits₃_fst E i j k)) (hy.cast (bits₃_snd E i j k)) h

theorem compBits_end : (E.compBits i j k t x y).res (c.side true) = y.res (c.side true) :=
  (hE.res _).nice.comp_end (hx.cast (bits₃_fst E i j k)) (hy.cast (bits₃_snd E i j k)) h

theorem compBits_res (ρ : Map c' c) :
    (E.res ρ.sq).compBits i j k (t.subst ρ.sub) (x.res ρ.sq) (y.res ρ.sq) =
      (E.compBits i j k t x y).res ρ.sq := by
  refine Eq.trans ?_ ((hE.res _).nice.comp_res (hx.cast (bits₃_fst E i j k))
    (hy.cast (bits₃_snd E i j k)) h ρ)
  rw [compBits, res_res, res_res, Stage.bits₃_res]

end Bits

section Link

variable {T : Code c} (hT : T.Good) {t : Tm S} {x y : Value c.sq}
  (hx : (T.res c.pr).Rt _ (.id _) t x) (hy : (T.res c.pr).Rt _ (.id _) t y)
  (h : x.res (c.side true) = y.res (c.side false))
include hT hx hy h

/-- The composite is right. -/
theorem link_right : (T.res c.pr).Rt _ (.id _) t (T.link t x y) :=
  ((hT.res _).nice.comp_right (hx.cast (pr₃_fst T)) (hy.cast (pr₃_snd T)) h).cast (pr₃_out T).symm

theorem link_start : (T.link t x y).res (c.side false) = x.res (c.side false) :=
  (hT.res _).nice.comp_start (hx.cast (pr₃_fst T)) (hy.cast (pr₃_snd T)) h

theorem link_end : (T.link t x y).res (c.side true) = y.res (c.side true) :=
  (hT.res _).nice.comp_end (hx.cast (pr₃_fst T)) (hy.cast (pr₃_snd T)) h

theorem link_res (ρ : Map c' c) :
    (T.res ρ).link (t.subst ρ.sub) (x.res ρ.sq) (y.res ρ.sq) = (T.link t x y).res ρ.sq := by
  refine Eq.trans ?_ ((hT.res _).nice.comp_res (hx.cast (pr₃_fst T)) (hy.cast (pr₃_snd T)) h ρ)
  rw [link, res_res, res_res, Stage.pr₃_res]

end Link

/-- The restriction to the side `e` of a code over two sides. -/
theorem compBits_same {E : Code c.sq} (_ : E.Good) (i : Bool) {t : Tm S} {x y : Value c.sq} :
    E.compBits i i i t x y = (E.res (c.side i)).link t x y := by
  rw [compBits, link, res_res]
  exact congrArg (fun ρ => (E.res ρ).comp t x y)
    (Map.ext (World.Hom.comp_id _).symm (funext fun ⟨k, x⟩ => by cases x <;> rfl))

end Code.Good

end ComputationalPaths.DependentPath
