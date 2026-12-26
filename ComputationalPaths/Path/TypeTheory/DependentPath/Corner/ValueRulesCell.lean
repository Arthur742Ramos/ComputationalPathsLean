/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.ExtEta

/-!
# The value of the law for the two value rules

The step `fnExtBeta` for the family of trivial paths has the value `un (kon c)`, and the simple
value rule gives a composite of the same path with two trivial ones (`Corner/SoundValueRules.lean`).

* `trl`, `trr`: composition of a path between paths with a path.
* `units`: **the path between the two**, natural in the given path.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

section
variable {W : T.{u} K} {a b c : Sec W.fm.toPre}

/-- Composition with a path on the right, along a path between paths. -/
noncomputable def trl {q q' : Sec (W.path a b).fm.toPre}
    (U : Sec ((W.path a b).path q q').fm.toPre) (p : Sec (W.path b c).fm.toPre) :
    Sec ((W.path a c).path (tr' q p) (tr' q' p)).fm.toPre :=
  ofLine (X := (W.path a c).fm)
    (tr' (W := W.sub pr) (a := a.sub pr) (b := b.sub pr) (c := c.sub pr)
      (line (X := (W.path a b).fm) U) (p.sub pr))
    (congrArg (tr' · p) (line_left (X := (W.path a b).fm) U))
    (congrArg (tr' · p) (line_right (X := (W.path a b).fm) U))

/-- Composition with a path on the left, along a path between paths. -/
noncomputable def trr (q : Sec (W.path a b).fm.toPre) {p p' : Sec (W.path b c).fm.toPre}
    (U : Sec ((W.path b c).path p p').fm.toPre) :
    Sec ((W.path a c).path (tr' q p) (tr' q p')).fm.toPre :=
  ofLine (X := (W.path a c).fm)
    (tr' (W := W.sub pr) (a := a.sub pr) (b := b.sub pr) (c := c.sub pr)
      (q.sub pr) (line (X := (W.path b c).fm) U))
    (congrArg (tr' q) (line_left (X := (W.path b c).fm) U))
    (congrArg (tr' q) (line_right (X := (W.path b c).fm) U))

/-- The computed value of `Tm.map` is a composite with a constant path. -/
theorem mv_eq (p : Sec (W.path a b).fm.toPre) : mv p = tr' (kon a) p := by
  refine congrArg (fun s => recast (W := W) rfl (line_right (X := W.fm) p)
    (Fm.tr ((W.sub pr).path (a.sub pr) (line (X := W.fm) p)).fm s))
    (Dv.inj (X := (W.path a ((line (X := W.fm) p).sub (side false id)))) ?_)
  exact Eq.trans (b := Dv.mk (W.path a a) (kon a)) (conn_left p)
    (recast_dv (W := W) (a := a) rfl (line_left (X := W.fm) p).symm (kon a)).symm

/-- Composition with a constant path on the left. -/
noncomputable def lunit (p : Sec (W.path a b).fm.toPre) :
    Sec ((W.path a b).path (tr' (kon a) p) p).fm.toPre :=
  recast (W := W.path a b) (mv_eq p) rfl (un p)

/-- **The value of the law for the two value rules**: a path from `p` to its composite with the
values of `Tm.map` and `Tm.symm` for constant paths. -/
noncomputable def units (p : Sec (W.path a b).fm.toPre) :
    Sec ((W.path a b).path p (tr' (mv (kon a)) (tr' p (mv (kon b))))).fm.toPre :=
  pinv (W := W.path a b) (tr' (W := W.path a b) (b := tr' (kon a) p)
    (tr' (W := W.path a b) (b := tr' (mv (kon a)) p)
      (trr (mv (kon a)) (tr' (W := W.path a b) (b := tr' p (kon b)) (trr p (un (kon b)))
        (runit p))) (trl (un (kon a)) p)) (lunit p))

theorem trl_sub {q q' : Sec (W.path a b).fm.toPre} (U : Sec ((W.path a b).path q q').fm.toPre)
    (p : Sec (W.path b c).fm.toPre) (f : L → K) : (trl U p).sub f =
      trl (W := W.sub f) (a := a.sub f) (b := b.sub f) (c := c.sub f) (q := q.sub f)
        (q' := q'.sub f) (U.sub f) (p.sub f) := rfl

theorem trr_sub (q : Sec (W.path a b).fm.toPre) {p p' : Sec (W.path b c).fm.toPre}
    (U : Sec ((W.path b c).path p p').fm.toPre) (f : L → K) : (trr q U).sub f =
      trr (W := W.sub f) (a := a.sub f) (b := b.sub f) (c := c.sub f) (p := p.sub f)
        (p' := p'.sub f) (q.sub f) (U.sub f) := rfl

theorem lunit_sub (p : Sec (W.path a b).fm.toPre) (f : L → K) :
    (lunit p).sub f = lunit (W := W.sub f) (a := a.sub f) (b := b.sub f) (p.sub f) := rfl

theorem trl_congr {W' : T.{u} K} {a' b' c' : Sec W'.fm.toPre} {q r : Sec (W.path a b).fm.toPre}
    {q' r' : Sec (W'.path a' b').fm.toPre} {U : Sec ((W.path a b).path q r).fm.toPre}
    {U' : Sec ((W'.path a' b').path q' r').fm.toPre} {p : Sec (W.path b c).fm.toPre}
    {p' : Sec (W'.path b' c').fm.toPre} (h : Dv.mk _ U = ⟨_, U'⟩) (k : Dv.mk _ p = ⟨_, p'⟩) :
    Dv.mk _ (trl U p) = ⟨_, trl U' p'⟩ := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := path_dv_inj h
  obtain ⟨rfl, k₁, k₂⟩ := T.path_inj h₀
  obtain ⟨-, -, l₂, l₃⟩ := path_dv_inj k
  cases k₁; cases k₂; cases h₁; cases h₂; cases h₃; cases l₂; cases l₃; rfl

theorem trr_congr {W' : T.{u} K} {a' b' c' : Sec W'.fm.toPre} {p r : Sec (W.path b c).fm.toPre}
    {p' r' : Sec (W'.path b' c').fm.toPre} {U : Sec ((W.path b c).path p r).fm.toPre}
    {U' : Sec ((W'.path b' c').path p' r').fm.toPre} {q : Sec (W.path a b).fm.toPre}
    {q' : Sec (W'.path a' b').fm.toPre} (k : Dv.mk _ q = ⟨_, q'⟩) (h : Dv.mk _ U = ⟨_, U'⟩) :
    Dv.mk _ (trr q U) = ⟨_, trr q' U'⟩ := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := path_dv_inj h
  obtain ⟨rfl, k₁, k₂⟩ := T.path_inj h₀
  obtain ⟨-, l₁, -, l₃⟩ := path_dv_inj k
  cases k₁; cases k₂; cases h₁; cases h₂; cases h₃; cases l₁; cases l₃; rfl

theorem units_congr {W' : T.{u} K} {a' b' : Sec W'.fm.toPre} {p : Sec (W.path a b).fm.toPre}
    {p' : Sec (W'.path a' b').fm.toPre} (h : Dv.mk _ p = ⟨_, p'⟩) :
    Dv.mk _ (units p) = ⟨_, units p'⟩ := by
  obtain ⟨rfl, h₁, h₂, h₃⟩ := path_dv_inj h; cases h₁; cases h₂; cases h₃; rfl

/-! ### Change of stage -/

section
variable {f : L → K} {W' : T.{u} L} {a' b' c' : Sec W'.fm.toPre}

theorem trl_at {q r : Sec (W.path a b).fm.toPre} {q' r' : Sec (W'.path a' b').fm.toPre}
    {U : Sec ((W.path a b).path q r).fm.toPre} {U' : Sec ((W'.path a' b').path q' r').fm.toPre}
    {p : Sec (W.path b c).fm.toPre} {p' : Sec (W'.path b' c').fm.toPre}
    (h : Dv.sub ⟨_, U⟩ f = ⟨_, U'⟩) (k : Dv.sub ⟨_, p⟩ f = ⟨_, p'⟩) :
    Dv.sub ⟨_, trl U p⟩ f = ⟨_, trl U' p'⟩ :=
  (show Dv.sub ⟨_, trl U p⟩ f = ⟨_, trl (W := W.sub f) (a := a.sub f) (b := b.sub f)
    (c := c.sub f) (q := q.sub f) (q' := r.sub f) (U.sub f) (p.sub f)⟩ from rfl).trans
      (trl_congr h k)

theorem trr_at {p r : Sec (W.path b c).fm.toPre} {p' r' : Sec (W'.path b' c').fm.toPre}
    {U : Sec ((W.path b c).path p r).fm.toPre} {U' : Sec ((W'.path b' c').path p' r').fm.toPre}
    {q : Sec (W.path a b).fm.toPre} {q' : Sec (W'.path a' b').fm.toPre}
    (k : Dv.sub ⟨_, q⟩ f = ⟨_, q'⟩) (h : Dv.sub ⟨_, U⟩ f = ⟨_, U'⟩) :
    Dv.sub ⟨_, trr q U⟩ f = ⟨_, trr q' U'⟩ :=
  (show Dv.sub ⟨_, trr q U⟩ f = ⟨_, trr (W := W.sub f) (a := a.sub f) (b := b.sub f)
    (c := c.sub f) (p := p.sub f) (p' := r.sub f) (q.sub f) (U.sub f)⟩ from rfl).trans
      (trr_congr k h)
end

theorem units_sub (p : Sec (W.path a b).fm.toPre) (f : L → K) : Dv.sub ⟨_, units p⟩ f =
    ⟨_, units (W := W.sub f) (a := a.sub f) (b := b.sub f) (p.sub f)⟩ := by
  unfold units
  exact pinv_at (tr'_at (tr'_at (trr_at rfl (tr'_at (trr_at rfl (un_at rfl)) (runit_at rfl)))
    (trl_at (un_at rfl) rfl)) rfl)

theorem units_at {f : L → K} {W' : T.{u} L} {a' b' : Sec W'.fm.toPre}
    {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.sub ⟨_, p⟩ f = ⟨_, p'⟩) : Dv.sub ⟨_, units p⟩ f = ⟨_, units p'⟩ :=
  (units_sub p f).trans (units_congr h)

theorem un_kon_sub (c : Sec W.fm.toPre) (f : L → K) : Dv.sub ⟨_, un (kon c)⟩ f =
    ⟨_, un (W := W.sub f) (a := c.sub f) (b := c.sub f) (kon (X := W.sub f) (c.sub f))⟩ :=
  un_at (p := kon c) (p' := kon (X := W.sub f) (c.sub f)) rfl

theorem units_un_kon_sub (c : Sec W.fm.toPre) (f : L → K) : Dv.sub ⟨_, units (un (kon c))⟩ f =
    ⟨_, units (un (kon (X := W.sub f) (c.sub f)))⟩ := units_at (un_kon_sub c f)

end

end ComputationalPaths.DependentPath.Corner
