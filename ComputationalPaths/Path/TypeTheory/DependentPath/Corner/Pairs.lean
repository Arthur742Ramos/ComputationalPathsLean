/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Fm

/-!
# Families over a type, and pairs

* `Fam X`: a family of types over the elements of `X`.  `Fam.cmp` is composition in a family over
  a line in `X`.
* `Fm.sig`: the type of pairs has composition: first in the first component, and then in the
  family over the line that this gives.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

/-- A family of types over the elements of `X`. -/
structure Fam (X : Pre.{u} K) where
  at' : {L : St} → (x : L → K) → X.fam x → Fm.{u} L
  nat : ∀ {L M : St} (f : M → L) (x : L → K) (u : X.fam x),
    at' (x ∘ f) (X.res f u) = (at' x u).sub f

/-- Change of stage for families. -/
@[reducible] def Fam.sub {X : Pre.{u} K} (Y : Fam X) (f : L → K) : Fam (X.sub f) where
  at' := fun x u => Y.at' (f ∘ x) u
  nat := fun g x u => Y.nat g (f ∘ x) u

theorem Fm.res_heq {X Y : Fm.{u} K} (h : X = Y) (f : M → L) {x : L → K} {a : X.fam x} {b : Y.fam x}
    (k : HEq a b) : HEq (X.res f a) (Y.res f b) := by subst h; cases k; rfl

namespace Fam
variable {X : Pre.{u} K} (Y : Fam X)

/-- The fibre over an element. -/
@[reducible] def D (x : L → K) (u : X.fam x) : Type u := (Y.at' x u).fam id

theorem D_res (f : M → L) {x : L → K} {u : X.fam x} {u' : X.fam (x ∘ f)} (h : u' = X.res f u) :
    (Y.at' x u).fam f = Y.D (x ∘ f) u' := by
  subst h; exact congrArg (fun A : Fm.{u} M => A.fam id) (Y.nat f x u).symm

/-- Restriction in the fibres. -/
def rs (f : M → L) {x : L → K} {u : X.fam x} {u' : X.fam (x ∘ f)} (h : u' = X.res f u)
    (a : Y.D x u) : Y.D (x ∘ f) u' := cast (Y.D_res f h) ((Y.at' x u).res f a)

theorem rs_heq (f : M → L) {x : L → K} {u : X.fam x} {u' : X.fam (x ∘ f)} (h : u' = X.res f u)
    (a : Y.D x u) : HEq (Y.rs f h a) ((Y.at' x u).res f a) := cast_heq _ _

theorem rs_id {x : L → K} {u : X.fam x} (h : u = X.res id u) (a : Y.D x u) :
    Y.rs id h a = a :=
  eq_of_heq ((Y.rs_heq id h a).trans (heq_of_eq ((Y.at' x u).res_id a)))

theorem rs_rs (f : M → L) (g : N → M) {x : L → K} {u : X.fam x} {u' : X.fam (x ∘ f)}
    (h : u' = X.res f u) {u'' : X.fam (x ∘ f ∘ g)} (h' : u'' = X.res g u')
    (k : u'' = X.res (f ∘ g) u) (a : Y.D x u) : Y.rs g h' (Y.rs f h a) = Y.rs (f ∘ g) k a := by
  subst h
  refine eq_of_heq ((Y.rs_heq g h' _).trans (HEq.trans ?_ (Y.rs_heq (f ∘ g) k a).symm))
  refine (Fm.res_heq (Y.nat f x u) g (b := (Y.at' x u).res f a) (Y.rs_heq f rfl a)).trans ?_
  exact heq_of_eq ((Y.at' x u).res_res f g a)

/-- Change of the element. -/
def mv {x : L → K} {u u' : X.fam x} (h : u = u') (a : Y.D x u) : Y.D x u' :=
  cast (congrArg (Y.D x) h) a

theorem mv_mv {x : L → K} {u u' u'' : X.fam x} (h : u = u') (h' : u' = u'') (a : Y.D x u) :
    Y.mv h' (Y.mv h a) = Y.mv (h.trans h') a := by subst h; rfl

theorem rs_mv (f : M → L) {x : L → K} {u u' : X.fam x} (h : u = u') {v : X.fam (x ∘ f)}
    (k : v = X.res f u') (a : Y.D x u) :
    Y.rs f k (Y.mv h a) = Y.rs f (k.trans (congrArg (X.res f) h.symm)) a := by subst h; rfl

theorem mv_rs (f : M → L) {x : L → K} {u : X.fam x} {v v' : X.fam (x ∘ f)}
    (k : v = X.res f u) (h : v = v') (a : Y.D x u) :
    Y.mv h (Y.rs f k a) = Y.rs f (h.symm.trans k) a := by subst h; rfl

/-- Partial elements of the family over a line. -/
structure Pt {γ : L → K} (w : X.fam γ) (ψ : Sieve L) where
  at' : {M : St} → (f : M → L) → ψ.mem f → Y.D (γ ∘ f) (X.res f w)
  res : ∀ {M N : St} (f : M → L) (g : N → M) (m : ψ.mem f) (m' : ψ.mem (f ∘ g)),
    Y.rs g (X.res_res f g w).symm (at' f m) = at' (f ∘ g) m'

variable {Y}

/-- Seen in the type over the line. -/
def Pt.flat {γ : L → K} {w : X.fam γ} {ψ : Sieve L} (s : Pt Y w ψ) :
    Corner.Pt (Y.at' γ w).toPre (id : L → L) ψ where
  at' := fun f m => cast (Y.D_res f rfl).symm (s.at' f m)
  res := fun f g m m' => by
    refine eq_of_heq (HEq.trans ?_ ((heq_of_eq (s.res f g m m')).trans (cast_heq _ _).symm))
    refine HEq.trans ?_ (Y.rs_heq g _ _).symm
    exact (Fm.res_heq (Y.nat f γ w) g (b := cast (Y.D_res f rfl).symm (s.at' f m))
      (cast_heq _ _).symm).symm

variable (Y)

/-- Composition in the family over a line. -/
def cmp {γ : St.dbl L → K} (w : X.fam γ) (χ : Sieve L) (e : Bool) (s : Pt Y w (χ.box e))
    {v : X.fam (γ ∘ side (!e) id)} (h : v = X.res (side (!e) id) w) :
    Y.D (γ ∘ side (!e) id) v :=
  cast (Y.D_res (side (!e) id) h) ((Y.at' γ w).comp id χ e s.flat)

theorem cmp_ext {γ : St.dbl L → K} (w : X.fam γ) (χ : Sieve L) (e : Bool) (s : Pt Y w (χ.box e))
    {v : X.fam (γ ∘ side (!e) id)} (h : v = X.res (side (!e) id) w) (f : M → L) (m : χ.mem f)
    {v' : X.fam (γ ∘ side (!e) f)} (k : v' = X.res f v) (k' : X.res (side (!e) f) w = v') :
    Y.rs f k (Y.cmp w χ e s h) = Y.mv k' (s.at' (side (!e) f) (.inl m)) := by
  subst k'; subst h
  refine eq_of_heq ((Y.rs_heq f k _).trans ?_)
  refine (Fm.res_heq (Y.nat (side (!e) id) γ w) f (b := (Y.at' γ w).comp id χ e s.flat)
    (cast_heq _ _)).trans ?_
  refine (heq_of_eq ((Y.at' γ w).ext id χ e s.flat f m)).trans ?_
  exact cast_heq _ _

theorem comp_heq' {A B : Fm.{u} L} (h : A = B) {γ : St.dbl M → L} {χ : Sieve M} {e : Bool}
    {s : Corner.Pt A.toPre γ (χ.box e)} {t : Corner.Pt B.toPre γ (χ.box e)}
    (k : ∀ {N : St} (f : N → St.dbl M) m, HEq (s.at' f m) (t.at' f m)) :
    HEq (A.comp γ χ e s) (B.comp γ χ e t) := by
  subst h; exact heq_of_eq (congrArg _ (Corner.Pt.ext fun f m => eq_of_heq (k f m)))

theorem cmp_nat {γ : St.dbl L → K} (w : X.fam γ) (χ : Sieve L) (e : Bool) (s : Pt Y w (χ.box e))
    {v : X.fam (γ ∘ side (!e) id)} (h : v = X.res (side (!e) id) w) (g : M → L)
    {v' : X.fam (γ ∘ side (!e) g)} (k : v' = X.res g v) {w' : X.fam (γ ∘ up g)}
    (hw : w' = X.res (up g) w) (k' : v' = X.res (side (!e) id) w')
    (t : Pt Y w' ((χ.pull g).box e))
    (ht : ∀ {N : St} (f : N → St.dbl M) (i) (j), HEq (t.at' f i) (s.at' (up g ∘ f) j)) :
    Y.rs g k (Y.cmp w χ e s h) = Y.cmp w' (χ.pull g) e t k' := by
  subst hw; subst h
  refine eq_of_heq ((Y.rs_heq g k _).trans ?_)
  refine (Fm.res_heq (Y.nat (side (!e) id) γ w) g (b := (Y.at' γ w).comp id χ e s.flat)
    (cast_heq _ _)).trans ?_
  refine (heq_of_eq ((Y.at' γ w).nat id χ e s.flat g)).trans (HEq.trans ?_ (cast_heq _ _).symm)
  refine (comp_heq' (Y.nat (up g) γ w) (γ := id) (s := t.flat)
      (t := ⟨fun f m => s.flat.at' (up g ∘ f) m,
    fun f g' m m' => s.flat.res (up g ∘ f) g' m m'⟩) fun f m => ?_).symm
  exact (cast_heq _ _).trans ((ht f m m).trans (cast_heq _ _).symm)

end Fam

/-! ## Pairs -/

section Sig
variable (X : Fm.{u} K) (Y : Fam X.toPre)

/-- Pairs, without composition. -/
@[reducible] def Pre.sig (X : Pre.{u} K) (Y : Fam X) : Pre.{u} K where
  fam := fun x => Σ u : X.fam x, Y.D x u
  res := fun f x p => ⟨X.res f p.1, Y.rs f rfl p.2⟩
  res_id := fun {L x} p => by
    have h := X.res_id p.1
    exact Sigma.ext h ((Y.rs_heq id rfl p.2).trans (heq_of_eq ((Y.at' x p.1).res_id p.2)))
  res_res := fun f g x p => Sigma.ext (X.res_res f g p.1) (by
    refine (heq_of_eq (Y.rs_rs f g rfl rfl (X.res_res f g p.1) p.2)).trans ?_
    exact (Y.rs_heq (f ∘ g) (X.res_res f g p.1) _).trans (Y.rs_heq (f ∘ g) rfl _).symm)

variable {X Y}
theorem Fam.pair_ext {X : Pre.{u} K} {Y : Fam X} {x : L → K} {p q : (X.sig Y).fam x}
    (h : p.1 = q.1) (h' : Y.mv h p.2 = q.2) : p = q := by
  rcases p with ⟨p, a⟩; rcases q with ⟨q, b⟩
  cases h; cases h'; rfl

/-- The first components. -/
def Pt.fst {X : Pre.{u} K} {Y : Fam X} {γ : L → K} {ψ : Sieve L} (s : Pt (X.sig Y) γ ψ) :
    Pt X γ ψ where
  at' := fun f m => (s.at' f m).1
  res := fun f g m m' => congrArg Sigma.fst (s.res f g m m')

theorem Fam.snd_congr {X : Pre.{u} K} {Y : Fam X} {x : L → K} {p q : (X.sig Y).fam x} (h : p = q)
    {u : X.fam x} (k : p.1 = u) (k' : q.1 = u) : Y.mv k p.2 = Y.mv k' q.2 := by subst h; rfl

/-- The second components, over an extension of the first ones. -/
def Pt.snd {X : Pre.{u} K} {Y : Fam X} {γ : L → K} {ψ : Sieve L} (s : Pt (X.sig Y) γ ψ)
    (w : X.fam γ) (h : ∀ {M : St} (f : M → L) (m : ψ.mem f), X.res f w = s.fst.at' f m) :
    Fam.Pt Y w ψ where
  at' := fun f m => Y.mv (h f m).symm (s.at' f m).2
  res := fun f g m m' => by
    refine (Y.rs_mv g (h f m).symm _ _).trans ?_
    have E := Fam.snd_congr (s.res f g m m')
      ((congrArg Sigma.fst (s.res f g m m')).trans (h _ m').symm) (h _ m').symm
    refine Eq.trans ?_ E
    exact (Y.mv_rs g rfl _ _).symm

variable (X Y)

/-- The composite of pairs. -/
def sigComp (γ : St.dbl L → K) (χ : Sieve L) (e : Bool) (s : Pt (X.toPre.sig Y) γ (χ.box e)) :
    (X.toPre.sig Y).fam (γ ∘ side (!e) id) :=
  ⟨X.comp γ χ e s.fst, Y.cmp (X.fill γ χ e s.fst) χ e
    (s.snd _ fun f m => X.fill_ext γ χ e s.fst f m) (X.fill_end γ χ e s.fst).symm⟩

/-- **Pairs.** -/
def Fm.sig : Fm.{u} K where
  toPre := X.toPre.sig Y
  comp := sigComp X Y
  ext := fun γ χ e s M f m => by
    have m₁ : (χ.box e).mem (side (!e) f) := Or.inl m
    refine Fam.pair_ext (X.ext γ χ e s.fst f m) ?_
    refine (Y.mv_rs f rfl _ _).trans ?_
    refine (Y.cmp_ext _ χ e _ (X.fill_end γ χ e s.fst).symm f m _
      (X.fill_ext γ χ e s.fst _ m₁)).trans ?_
    exact Y.mv_mv (X.fill_ext γ χ e s.fst _ m₁).symm _ (s.at' (side (!e) f) m₁).2
  nat := fun γ χ e s M g => by
    have hw : X.fill (γ ∘ up g) (χ.pull g) e (s.pull (up g) _ fun _ h => h).fst =
        X.res (up g) (X.fill γ χ e s.fst) :=
      (X.fill_nat g (fun _ => Iff.rfl) fun f i j => rfl).symm
    refine Fam.pair_ext (X.nat γ χ e s.fst g) ?_
    refine (Y.mv_rs g rfl _ _).trans ?_
    refine Y.cmp_nat (X.fill γ χ e s.fst) χ e (s.snd _ fun f m => X.fill_ext γ χ e s.fst f m)
      (X.fill_end γ χ e s.fst).symm g _ hw
      (X.fill_end (γ ∘ up g) (χ.pull g) e (s.pull (up g) _ fun _ h => h).fst).symm
      ((s.pull (up g) _ fun _ h => h).snd _ fun f m => X.fill_ext _ _ e _ f m) fun f i j => ?_
    exact (cast_heq _ _).trans (cast_heq _ _).symm

end Sig

theorem Fm.sig_sub (X : Fm.{u} K) (Y : Fam X.toPre) (f : L → K) :
    (X.sig Y).sub f = (X.sub f).sig (Y.sub f) := rfl

end ComputationalPaths.DependentPath.Corner
