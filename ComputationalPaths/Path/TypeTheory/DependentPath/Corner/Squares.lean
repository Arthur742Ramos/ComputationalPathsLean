/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Lines

/-!
# Composition of squares, and lines with given sides

* `Sq`: a square in a type from three of its sides, natural in the stage.
* `Ln`: a line from a given start that is given on a part.  They fill the fibres in
  `Inverse.lean`.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

/-- A square with one open side: `b` at `t = e`, `l` at `s = 0`, `r` at `s = 1`, `c` on a part. -/
structure Sq (X : Pre.{u} K) (x : L → K) (χ : Sieve L) (e : Bool) where
  b : X.fam (x ∘ pr : St.dbl L → K)
  l : X.fam (x ∘ pr : St.dbl L → K)
  r : X.fam (x ∘ pr : St.dbl L → K)
  c : Pt X (x ∘ pr ∘ pr : St.dbl (St.dbl L) → K) ((χ.pull pr).pull pr)
  hl : X.res (side e id) l = X.res (side false id) b
  hr : X.res (side e id) r = X.res (side true id) b
  cl : ∀ {M : St} (n : M → St.dbl (St.dbl L)) (m), (Sieve.at false).mem (pr ∘ n) →
    c.at' n m = X.res (nu ∘ n) l
  cr : ∀ {M : St} (n : M → St.dbl (St.dbl L)) (m), (Sieve.at true).mem (pr ∘ n) →
    c.at' n m = X.res (nu ∘ n) r
  cb : ∀ {M : St} (n : M → St.dbl (St.dbl L)) (m), (Sieve.at e).mem n →
    c.at' n m = X.res (pr ∘ n) b

namespace Sq
variable {X : Fm.{u} K} {x : L → K} {χ : Sieve L} {e : Bool} (S : Sq X.toPre x χ e)

/-- The left side. -/
def pl : Pt X.toPre (x ∘ pr ∘ pr : St.dbl (St.dbl L) → K) ((Sieve.at false).pull pr) where
  at' := fun n _ => X.res (nu ∘ n) S.l
  res := fun f g _ _ => X.res_res (nu ∘ f) g _

/-- The right side. -/
def pr' : Pt X.toPre (x ∘ pr ∘ pr : St.dbl (St.dbl L) → K) ((Sieve.at true).pull pr) where
  at' := fun n _ => X.res (nu ∘ n) S.r
  res := fun f g _ _ => X.res_res (nu ∘ f) g _

/-- The side at `e`. -/
def pb : Pt X.toPre (x ∘ pr ∘ pr : St.dbl (St.dbl L) → K) (.at e) where
  at' := fun n _ => X.res (pr ∘ n) S.b
  res := fun f g _ _ => X.res_res (pr ∘ f) g _

theorem lb (n : M → St.dbl (St.dbl L)) {i : Bool} (m : (Sieve.at i).mem (pr ∘ n))
    (m' : (Sieve.at e).mem n) (l : X.fam (x ∘ pr : St.dbl L → K))
    (h : X.res (side e id) l = X.res (side i id) S.b) : X.res (nu ∘ n) l = X.res (pr ∘ n) S.b :=
  (X.res_side l e (nu ∘ n) m' _ rfl).trans
    ((congrArg (X.res (pr ∘ pr ∘ n)) h).trans (X.res_side S.b i (pr ∘ n) m _ rfl).symm)

theorem a₁ (n : M → St.dbl (St.dbl L)) (m : ((Sieve.at true).pull pr).mem n)
    (m' : (Sieve.at e).mem n) : S.pr'.at' n m = S.pb.at' n m' := S.lb n m m' _ S.hr

/-- The right side and the side at `e`. -/
noncomputable def q₁ := S.pr'.or S.pb S.a₁
theorem a₂ (n : M → St.dbl (St.dbl L)) (m : ((Sieve.at false).pull pr).mem n)
    (m' : (((Sieve.at true).pull pr).or (.at e)).mem n) : S.pl.at' n m = S.q₁.at' n m' := by
  rcases m' with m' | m'
  · exact absurd ((m M.elt).symm.trans (m' M.elt)) Bool.false_ne_true
  · exact (S.lb n m m' _ S.hl).trans (Pt.or_right _ _ S.a₁ n m' _).symm

/-- Three sides. -/
noncomputable def q₂ := S.pl.or S.q₁ S.a₂
theorem a₃ (n : M → St.dbl (St.dbl L)) (m : ((χ.pull pr).pull pr).mem n)
    (m' : (((Sieve.at false).pull pr).or (((Sieve.at true).pull pr).or (.at e))).mem n) :
    S.c.at' n m = S.q₂.at' n m' := by
  rcases m' with m' | m'
  · exact (S.cl n m m').trans (Pt.or_left _ _ S.a₂ n m' _).symm
  · refine Eq.trans ?_ (Pt.or_right _ _ S.a₂ n m' _).symm
    rcases m' with m' | m'
    · exact (S.cr n m m').trans (Pt.or_left _ _ S.a₁ n m' _).symm
    · exact (S.cb n m m').trans (Pt.or_right _ _ S.a₁ n m' _).symm

/-- Three sides and the given part. -/
noncomputable def q₃ := S.c.or S.q₂ S.a₃

/-- Where the square is given. -/
def ps (χ : Sieve L) : Sieve (St.dbl L) := (χ.pull pr).or ((Sieve.at false).or (.at true))

theorem ps_mem {n : M → St.dbl (St.dbl L)} (m : ((ps χ).box e).mem n) :
    (((χ.pull pr).pull pr).or
      (((Sieve.at false).pull pr).or (((Sieve.at true).pull pr).or (.at e)))).mem n := by
  rcases m with (m | m | m) | m
  · exact Or.inl m
  · exact Or.inr (Or.inl m)
  · exact Or.inr (Or.inr (Or.inl m))
  · exact Or.inr (Or.inr (Or.inr m))

/-- The same on a box. -/
noncomputable def q : Pt X.toPre (x ∘ pr ∘ pr : St.dbl (St.dbl L) → K) ((ps χ).box e) :=
  S.q₃.pull id _ fun _ => ps_mem

theorem at_c (n : M → St.dbl (St.dbl L)) (m : ((χ.pull pr).pull pr).mem n) (m') :
    S.q.at' n m' = S.c.at' n m := Pt.or_left _ _ S.a₃ n m (ps_mem m')
theorem at_l (n : M → St.dbl (St.dbl L)) (m : ((Sieve.at false).pull pr).mem n) (m') :
    S.q.at' n m' = X.res (nu ∘ n) S.l := by
  have i : (((Sieve.at false).pull pr).or (((Sieve.at true).pull pr).or (.at e))).mem n := Or.inl m
  exact (Pt.or_right _ _ S.a₃ n i (ps_mem m')).trans (Pt.or_left _ _ S.a₂ n m i)
theorem at_r (n : M → St.dbl (St.dbl L)) (m : ((Sieve.at true).pull pr).mem n) (m') :
    S.q.at' n m' = X.res (nu ∘ n) S.r := by
  have j : (((Sieve.at true).pull pr).or (.at e)).mem n := Or.inl m
  have i : (((Sieve.at false).pull pr).or (((Sieve.at true).pull pr).or (.at e))).mem n := Or.inr j
  exact (Pt.or_right _ _ S.a₃ n i (ps_mem m')).trans
    ((Pt.or_right _ _ S.a₂ n j i).trans (Pt.or_left _ _ S.a₁ n m j))
theorem at_b (n : M → St.dbl (St.dbl L)) (m : (Sieve.at e).mem n) (m') :
    S.q.at' n m' = X.res (pr ∘ n) S.b := by
  have j : (((Sieve.at true).pull pr).or (.at e)).mem n := Or.inr m
  have i : (((Sieve.at false).pull pr).or (((Sieve.at true).pull pr).or (.at e))).mem n := Or.inr j
  exact (Pt.or_right _ _ S.a₃ n i (ps_mem m')).trans
    ((Pt.or_right _ _ S.a₂ n j i).trans (Pt.or_right _ _ S.a₁ n m j))

/-- The open side. -/
noncomputable def out : X.fam (x ∘ pr : St.dbl L → K) := X.comp (x ∘ pr ∘ pr) (ps χ) e S.q

theorem out_l : X.res (side false id) S.out = X.res (side (!e) id) S.l := by
  have m : (ps χ).mem (side false id) := Or.inr (Or.inl fun _ => rfl)
  exact (X.ext _ _ _ _ (side false id) m).trans (S.at_l _ (fun _ => rfl) _)
theorem out_r : X.res (side true id) S.out = X.res (side (!e) id) S.r := by
  have m : (ps χ).mem (side true id) := Or.inr (Or.inr fun _ => rfl)
  exact (X.ext _ _ _ _ (side true id) m).trans (S.at_r _ (fun _ => rfl) _)
theorem out_c (n : M → St.dbl L) (m : (χ.pull pr).mem n) :
    X.res n S.out = S.c.at' (side (!e) n) m := by
  have m' : (ps χ).mem n := Or.inl m
  exact (X.ext _ _ _ _ n m').trans (S.at_c (side (!e) n) m _)

theorem out_nat (g : M → L) {χ' : Sieve M} (hχ : ∀ {N : St} (f : N → M), χ'.mem f ↔ χ.mem (g ∘ f))
    (S' : Sq X.toPre (x ∘ g) χ' e) (hb : S'.b = X.res (up g) S.b) (hl : S'.l = X.res (up g) S.l)
    (hr : S'.r = X.res (up g) S.r)
    (hc : ∀ {N : St} (n : N → St.dbl (St.dbl M)) (m) (m'),
      S'.c.at' n m = S.c.at' (up (up g) ∘ n) m') : X.res (up g) S.out = S'.out := by
  refine X.nat' (up g) (fun f => or_congr (hχ (pr ∘ f)) Iff.rfl) fun f i j => ?_
  rcases ps_mem i with m | m | m | m
  · exact (S'.at_c f m i).trans ((hc f m ((hχ _).1 m)).trans
      (S.at_c (up (up g) ∘ f) ((hχ _).1 m) j).symm)
  · refine (S'.at_l f m i).trans (Eq.trans ?_ (S.at_l (up (up g) ∘ f) m j).symm)
    exact (congrArg (X.res (nu ∘ f)) hl).trans (X.res_res (up g) (nu ∘ f) S.l)
  · refine (S'.at_r f m i).trans (Eq.trans ?_ (S.at_r (up (up g) ∘ f) m j).symm)
    exact (congrArg (X.res (nu ∘ f)) hr).trans (X.res_res (up g) (nu ∘ f) S.r)
  · refine (S'.at_b f m i).trans (Eq.trans ?_ (S.at_b (up (up g) ∘ f) m j).symm)
    exact (congrArg (X.res (pr ∘ f)) hb).trans (X.res_res (up g) (pr ∘ f) S.b)
end Sq

/-! ## A line from one end, given on a part -/

/-- One end of a line, and the line on a part. -/
structure Ln (X : Pre.{u} K) (x : L → K) (χ : Sieve L) (e : Bool) where
  b : X.fam x
  c : Pt X (x ∘ pr : St.dbl L → K) (χ.pull pr)
  cb : ∀ {M : St} (n : M → St.dbl L) (m), (Sieve.at e).mem n → c.at' n m = X.res (pr ∘ n) b

namespace Ln
variable {X : Fm.{u} K} {x : L → K} {χ : Sieve L} {e : Bool} (S : Ln X.toPre x χ e)

/-- The start. -/
def pb : Pt X.toPre (x ∘ pr : St.dbl L → K) (.at e) where
  at' := fun n _ => X.res (pr ∘ n) S.b
  res := fun f g _ _ => X.res_res (pr ∘ f) g _

/-- The start and the given part. -/
noncomputable def q : Pt X.toPre (x ∘ pr : St.dbl L → K) (χ.box e) := S.c.or S.pb S.cb

/-- The line. -/
noncomputable def out : X.fam (x ∘ pr : St.dbl L → K) := X.fill (x ∘ pr) χ e S.q

theorem out_c (n : M → St.dbl L) (m : (χ.pull pr).mem n) : X.res n S.out = S.c.at' n m := by
  have m' : (χ.box e).mem n := Or.inl m
  exact (X.fill_ext _ _ _ _ n m').trans (Pt.or_left _ _ S.cb n m _)

theorem out_b : X.res (side e id) S.out = S.b := by
  have m : (Sieve.at e).mem (side e (id : L → L)) := fun _ => rfl
  have m' : (χ.box e).mem (side e id) := Or.inr m
  exact (X.fill_ext _ _ _ _ _ m').trans ((Pt.or_right _ _ S.cb _ m _).trans (X.res_id _))

theorem out_nat (g : M → L) {χ' : Sieve M} (hχ : ∀ {N : St} (f : N → M), χ'.mem f ↔ χ.mem (g ∘ f))
    (S' : Ln X.toPre (x ∘ g) χ' e) (hb : S'.b = X.res g S.b)
    (hc : ∀ {N : St} (n : N → St.dbl M) (m) (m'), S'.c.at' n m = S.c.at' (up g ∘ n) m') :
    X.res (up g) S.out = S'.out := by
  refine X.fill_nat g (fun f => hχ f) fun f i j => ?_
  rcases i with m | m
  · exact (Pt.or_left _ _ S'.cb f m _).trans ((hc f m ((hχ _).1 m)).trans
      (Pt.or_left _ _ S.cb (up g ∘ f) ((hχ _).1 m) _).symm)
  · refine (Pt.or_right _ _ S'.cb f m _).trans (Eq.trans ?_
      (Pt.or_right _ _ S.cb (up g ∘ f) m _).symm)
    exact (congrArg (X.res (pr ∘ f)) hb).trans (X.res_res g (pr ∘ f) S.b)
end Ln

end ComputationalPaths.DependentPath.Corner
