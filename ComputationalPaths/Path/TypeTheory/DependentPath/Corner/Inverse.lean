/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Squares

/-!
# A map with an inverse has trivial fibres

`Qi K` is a map between two types over `K` with an inverse and the paths of the two round trips.
No triangle is assumed.  Still every partial point of a fibre extends to a total one
(`Pb.out_ext`, `Pb.out_nat`), by the usual correction of one of the paths.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

/-- A map with an inverse, up to paths. -/
structure Qi (K : St) where
  A : Fm.{u} K
  B : Fm.{u} K
  f : {L : St} → {x : L → K} → A.fam x → B.fam x
  g : {L : St} → {x : L → K} → B.fam x → A.fam x
  h : {L : St} → {x : L → K} → A.fam x → A.fam (x ∘ pr : St.dbl L → K)
  k : {L : St} → {x : L → K} → B.fam x → B.fam (x ∘ pr : St.dbl L → K)
  f_nat : ∀ {L M : St} (n : M → L) {x : L → K} (a : A.fam x), B.res n (f a) = f (A.res n a)
  g_nat : ∀ {L M : St} (n : M → L) {x : L → K} (b : B.fam x), A.res n (g b) = g (B.res n b)
  h_nat : ∀ {L M : St} (n : M → L) {x : L → K} (a : A.fam x), A.res (up n) (h a) = h (A.res n a)
  k_nat : ∀ {L M : St} (n : M → L) {x : L → K} (b : B.fam x), B.res (up n) (k b) = k (B.res n b)
  h0 : ∀ {L : St} {x : L → K} (a : A.fam x), A.res (side false id) (h a) = g (f a)
  h1 : ∀ {L : St} {x : L → K} (a : A.fam x), A.res (side true id) (h a) = a
  k0 : ∀ {L : St} {x : L → K} (b : B.fam x), B.res (side false id) (k b) = f (g b)
  k1 : ∀ {L : St} {x : L → K} (b : B.fam x), B.res (side true id) (k b) = b

/-- Change of stage. -/
@[reducible] def Qi.sub (D : Qi.{u} K) (n : L → K) : Qi.{u} L where
  A := D.A.sub n
  B := D.B.sub n
  f := D.f
  g := D.g
  h := D.h
  k := D.k
  f_nat := fun m _ b => D.f_nat m b
  g_nat := fun m _ b => D.g_nat m b
  h_nat := fun m _ b => D.h_nat m b
  k_nat := fun m _ b => D.k_nat m b
  h0 := D.h0
  h1 := D.h1
  k0 := D.k0
  k1 := D.k1

/-- A point of the target, with a preimage up to a path on a part. -/
structure Pb (D : Qi.{u} K) (x : L → K) where
  y : D.B.fam x
  χ : Sieve L
  a : Pt D.A.toPre x χ
  p : Pt D.B.toPre (x ∘ pr : St.dbl L → K) (χ.pull pr)
  p0 : ∀ {M : St} (n : M → St.dbl L) (m), (Sieve.at false).mem n → p.at' n m = D.f
      (a.at' (pr ∘ n) m)
  p1 : ∀ {M : St} (n : M → St.dbl L) (m), (Sieve.at true).mem n → p.at' n m = D.B.res (pr ∘ n) y

theorem Pre.res_gr (X : Pre.{u} K) {z : M → K} (p : X.fam (z ∘ pr : St.dbl M → K))
    (n : M → St.dbl L)
    {i : Bool} (m : (Sieve.at i).mem n) : X.res (gr₀ n) p = X.res (side i id) p :=
  (X.res_side p i (gr₀ n) m _ rfl).trans (X.res_id _)

theorem Pre.res_pr (X : Pre.{u} K) {z : M → K} (a : X.fam z) (i : Bool) :
    X.res (side i id) (X.res pr a) = a := (X.res_res _ _ _).trans (X.res_id a)

namespace Pb
variable {D : Qi.{u} K} {x : L → K} (P : Pb D x)

/-- The data of the line from the preimage of the given element. -/
noncomputable def l₁ : Ln D.A.toPre x P.χ true where
  b := D.g P.y
  c := ⟨fun n m => D.g (P.p.at' n m), fun f n m m' =>
      (D.g_nat n _).trans (congrArg D.g (P.p.res f n m m'))⟩
  cb := fun n m m' => (congrArg D.g (P.p1 n m m')).trans (D.g_nat _ _).symm

/-- The new element: the end of that line. -/
noncomputable def z : D.A.fam x := D.A.res (side false id) P.l₁.out

theorem z_on (n : M → L) (m : P.χ.mem n) : D.A.res n P.z = D.g (D.f (P.a.at' n m)) :=
  (D.A.res_res _ _ _).trans ((P.l₁.out_c (side false n) m).trans
    (congrArg D.g (P.p0 (side false n) m fun _ => rfl)))

/-- The paths of `h` on the part. -/
def hs (Ψ : Sieve N) (j : N → St.dbl L) (hj : ∀ {M : St} (n : M → N), Ψ.mem n → P.χ.mem
    (pr ∘ j ∘ n)) :
    Pt D.A.toPre (x ∘ pr ∘ j) Ψ where
  at' := fun n m => D.A.res (gr₀ (j ∘ n)) (D.h (P.a.at' (pr ∘ j ∘ n) (hj n m)))
  res := fun f n m m' => by
    refine (D.A.res_res _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun a => D.A.res (gr₀ (j ∘ f ∘ n)) (D.h a))
      (P.a.res (pr ∘ j ∘ f) n (hj f m) (hj _ m')))
    exact ((congrArg (D.A.res (gr₀ (j ∘ f ∘ n))) (D.h_nat n _)).symm.trans (D.A.res_res _ _ _)).symm

/-- The line back from the new element. -/
noncomputable def l₂ : Ln D.A.toPre x P.χ false where
  b := P.z
  c := P.hs (P.χ.pull pr) id fun _ m => m
  cb := fun n m m' => (D.A.res_gr _ n m').trans ((D.h0 _).trans (P.z_on (pr ∘ n) m).symm)

/-- The preimage. -/
noncomputable def e : D.A.fam x := D.A.res (side true id) P.l₂.out

theorem e_on (n : M → L) (m : P.χ.mem n) : D.A.res n P.e = P.a.at' n m :=
  (D.A.res_res _ _ _).trans ((P.l₂.out_c (side true n) m).trans (D.h1 _))

/-- The first square, for the round trip in `A`. -/
noncomputable def s₃ : Sq D.A.toPre x P.χ true where
  b := D.A.res pr P.e
  l := P.l₂.out
  r := D.h P.e
  c := P.hs ((P.χ.pull pr).pull pr) nu fun _ m => m
  hl := (D.A.res_pr P.e false).symm
  hr := (D.h1 _).trans (D.A.res_pr P.e true).symm
  cl := fun n m m' => (P.l₂.out_c (nu ∘ n) m).symm
  cr := fun n m m' => by
    refine Eq.trans ?_ (D.A.res_res (up (pr ∘ pr ∘ n)) (gr₀ n) (D.h P.e))
    refine congrArg (D.A.res (gr₀ n)) (Eq.trans ?_ (D.h_nat _ _).symm)
    exact congrArg D.h (P.e_on (pr ∘ pr ∘ n) m).symm
  cb := fun n m m' => (D.A.res_gr _ n m').trans ((D.h1 _).trans
    ((P.e_on (pr ∘ pr ∘ n) m).symm.trans (D.A.res_res pr (pr ∘ n) _).symm))

theorem s₃_on (n : M → St.dbl L) (m : (P.χ.pull pr).mem n) :
    D.A.res n P.s₃.out = D.g (D.f (P.a.at' (pr ∘ n) m)) := (P.s₃.out_c n m).trans (D.h0 _)

/-- The second square, which corrects it. -/
noncomputable def s₄ : Sq D.A.toPre x P.χ false where
  b := P.l₁.out
  l := P.s₃.out
  r := D.A.res pr (D.g P.y)
  c := ⟨fun n m => D.g (P.p.at' (pr ∘ n) m), fun f n m m' => (D.g_nat n _).trans
    (congrArg D.g (P.p.res (pr ∘ f) n m m'))⟩
  hl := P.s₃.out_l.trans P.l₂.out_b
  hr := (D.A.res_pr _ false).trans P.l₁.out_b.symm
  cl := fun n m m' => (congrArg D.g (P.p0 (pr ∘ n) m m')).trans (P.s₃_on (nu ∘ n) m).symm
  cr := fun n m m' => (congrArg D.g (P.p1 (pr ∘ n) m m')).trans
    ((D.g_nat _ _).symm.trans (D.A.res_res pr (nu ∘ n) _).symm)
  cb := fun n m _ => (P.l₁.out_c (pr ∘ n) m).symm

/-- The third square, in `B`.  Its last side is the new path. -/
noncomputable def s₅ : Sq D.B.toPre x P.χ false where
  b := D.f P.s₄.out
  l := D.k (D.f P.e)
  r := D.k P.y
  c := ⟨fun n m => D.B.res (gr₀ n) (D.k (P.p.at' (pr ∘ n) m)), fun f n m m' => by
    refine (D.B.res_res _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun a => D.B.res (gr₀ (f ∘ n)) (D.k a)) (P.p.res (pr ∘ f) n m m'))
    exact ((congrArg (D.B.res (gr₀ (f ∘ n))) (D.k_nat n _)).symm.trans (D.B.res_res _ _ _)).symm⟩
  hl := (D.k0 _).trans ((congrArg D.f (P.s₄.out_l.trans (P.s₃.out_r.trans (D.h0 _))).symm).trans
    (D.f_nat _ _).symm)
  hr := (D.k0 _).trans ((congrArg D.f (P.s₄.out_r.trans (D.A.res_pr _ true)).symm).trans
    (D.f_nat _ _).symm)
  cl := fun n m m' => by
    refine Eq.trans ?_ (D.B.res_res (up (pr ∘ pr ∘ n)) (gr₀ n) (D.k (D.f P.e)))
    refine congrArg (D.B.res (gr₀ n)) (Eq.trans ?_ (D.k_nat (pr ∘ pr ∘ n) (D.f P.e)).symm)
    refine congrArg D.k ((P.p0 (pr ∘ n) m m').trans (Eq.trans ?_ (D.f_nat (pr ∘ pr ∘ n) P.e).symm))
    exact congrArg D.f (P.e_on (pr ∘ pr ∘ n) m).symm
  cr := fun n m m' => by
    refine Eq.trans ?_ (D.B.res_res (up (pr ∘ pr ∘ n)) (gr₀ n) (D.k P.y))
    refine congrArg (D.B.res (gr₀ n)) (Eq.trans ?_ (D.k_nat (pr ∘ pr ∘ n) P.y).symm)
    exact congrArg D.k (P.p1 (pr ∘ n) m m')
  cb := fun n m m' => (D.B.res_gr _ n m').trans ((D.k0 _).trans (Eq.trans
    (congrArg D.f (P.s₄.out_c (pr ∘ n) m).symm) (D.f_nat _ _).symm))

/-- The path from the value of the preimage. -/
noncomputable def q : D.B.fam (x ∘ pr : St.dbl L → K) := P.s₅.out

theorem q_left : D.B.res (side false id) P.q = D.f P.e := P.s₅.out_l.trans (D.k1 _)
theorem q_right : D.B.res (side true id) P.q = P.y := P.s₅.out_r.trans (D.k1 _)
theorem q_on (n : M → St.dbl L) (m : (P.χ.pull pr).mem n) : D.B.res n P.q = P.p.at' n m :=
  (P.s₅.out_c n m).trans (D.k1 _)

/-! ### Stability -/

/-- Two problems over a map. -/
structure Over (P : Pb D x) (g : M → L) (P' : Pb D (x ∘ g)) : Prop where
  y : P'.y = D.B.res g P.y
  χ : ∀ {N : St} (f : N → M), P'.χ.mem f ↔ P.χ.mem (g ∘ f)
  a : ∀ {N : St} (f : N → M) (m) (m'), P'.a.at' f m = P.a.at' (g ∘ f) m'
  p : ∀ {N : St} (f : N → St.dbl M) (m) (m'), P'.p.at' f m = P.p.at' (up g ∘ f) m'

section
variable {P} {g : M → L} {P' : Pb D (x ∘ g)} (O : Over P g P')
include O

theorem Over.l₁ : D.A.res (up g) P.l₁.out = P'.l₁.out :=
  P.l₁.out_nat g O.χ P'.l₁ ((congrArg D.g O.y).trans (D.g_nat _ _).symm) fun n m m' =>
    congrArg D.g (O.p n m m')

theorem Over.z : P'.z = D.A.res g P.z :=
  (congrArg (D.A.res (side false id)) O.l₁.symm).trans
    ((D.A.res_res _ _ _).trans (D.A.res_res (side false id) g P.l₁.out).symm)

theorem Over.l₂ : D.A.res (up g) P.l₂.out = P'.l₂.out :=
  P.l₂.out_nat g O.χ P'.l₂ O.z fun n _ _ =>
    congrArg (fun a => D.A.res (gr₀ n) (D.h a)) (O.a _ _ _)

theorem Over.e : P'.e = D.A.res g P.e :=
  (congrArg (D.A.res (side true id)) O.l₂.symm).trans
    ((D.A.res_res _ _ _).trans (D.A.res_res (side true id) g P.l₂.out).symm)

theorem Over.s₃ : D.A.res (up g) P.s₃.out = P'.s₃.out :=
  P.s₃.out_nat g O.χ P'.s₃
    ((congrArg (D.A.res pr) O.e).trans
      ((D.A.res_res _ _ _).trans (D.A.res_res pr (up g) P.e).symm))
    O.l₂.symm ((congrArg D.h O.e).trans (D.h_nat _ _).symm) fun n _ _ =>
    congrArg (fun a => D.A.res (gr₀ n) (D.h a)) (O.a _ _ _)

theorem Over.s₄ : D.A.res (up g) P.s₄.out = P'.s₄.out :=
  P.s₄.out_nat g O.χ P'.s₄ O.l₁.symm O.s₃.symm
    ((congrArg (D.A.res pr) ((congrArg D.g O.y).trans (D.g_nat _ _).symm)).trans
      ((D.A.res_res _ _ _).trans (D.A.res_res pr (up g) (D.g P.y)).symm)) fun _ _ _ =>
    congrArg D.g (O.p _ _ _)

theorem Over.q : P'.q = D.B.res (up g) P.q :=
  (P.s₅.out_nat g O.χ P'.s₅ ((congrArg D.f O.s₄.symm).trans (D.f_nat _ _).symm)
    ((congrArg D.k ((congrArg D.f O.e).trans (D.f_nat _ _).symm)).trans (D.k_nat _ _).symm)
    ((congrArg D.k O.y).trans (D.k_nat _ _).symm) fun n _ _ =>
    congrArg (fun a => D.B.res (gr₀ n) (D.k a)) (O.p _ _ _)).symm
end
end Pb

end ComputationalPaths.DependentPath.Corner
