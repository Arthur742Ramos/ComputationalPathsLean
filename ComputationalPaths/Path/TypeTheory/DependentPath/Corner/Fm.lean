/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.UnivComp

/-!
# Types over a stage

`Fm K` is a type over the stage `K`: a family over the maps into `K` with composition.  Change of
stage (`Fm.sub`) computes by definition, which the interpretation of terms needs.

* `Sec X`: the sections, which are the values of terms.
* `Fm.fill`: the line of a composite, as in `Stages.lean`.
* `Fm.tr`: transport of a section along a line of types.
* `Fm.path`: the type of paths between two sections, and `Fm.path_sub`, its change of stage.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

/-- A family over the maps into `K`. -/
structure Pre (K : St) where
  fam : {L : St} → (L → K) → Type u
  res : {L M : St} → (f : M → L) → {x : L → K} → fam x → fam (x ∘ f)
  res_id : ∀ {L : St} {x : L → K} (a : fam x), res id a = a
  res_res : ∀ {L M N : St} (f : M → L) (g : N → M) {x : L → K} (a : fam x),
    res g (res f a) = res (f ∘ g) a

/-- Partial elements. -/
structure Pt (X : Pre.{u} K) {L : St} (γ : L → K) (ψ : Sieve L) where
  at' : {M : St} → (f : M → L) → ψ.mem f → X.fam (γ ∘ f)
  res : ∀ {M N : St} (f : M → L) (g : N → M) (m : ψ.mem f) (m' : ψ.mem (f ∘ g)),
    X.res g (at' f m) = at' (f ∘ g) m'

@[ext] theorem Pt.ext {X : Pre.{u} K} {γ : L → K} {ψ : Sieve L} {s t : Pt X γ ψ}
    (h : ∀ {M : St} (f : M → L) (m : ψ.mem f), s.at' f m = t.at' f m) : s = t := by
  rcases s with ⟨s, _⟩; rcases t with ⟨t, _⟩
  obtain rfl : @s = @t := by funext M f m; exact h f m
  rfl

/-- Restriction of a partial element. -/
def Pt.pull {X : Pre.{u} K} {γ : L → K} {ψ : Sieve L} (s : Pt X γ ψ) (g : M → L) (ψ' : Sieve M)
    (h : ∀ {N : St} (f : N → M), ψ'.mem f → ψ.mem (g ∘ f)) : Pt X (γ ∘ g) ψ' where
  at' := fun f m => s.at' (g ∘ f) (h f m)
  res := fun f f' m m' => s.res (g ∘ f) f' (h f m) (h _ m')

/-- A type over a stage: a family with composition. -/
structure Fm (K : St) extends Pre.{u} K where
  comp : {L : St} → (γ : St.dbl L → K) → (χ : Sieve L) → (e : Bool) → Pt toPre γ (χ.box e) →
    fam (γ ∘ side (!e) id)
  ext : ∀ {L : St} (γ : St.dbl L → K) (χ : Sieve L) (e : Bool) (s : Pt toPre γ (χ.box e)) {M : St}
    (f : M → L) (m : χ.mem f), res f (comp γ χ e s) = s.at' (side (!e) f) (.inl m)
  nat : ∀ {L : St} (γ : St.dbl L → K) (χ : Sieve L) (e : Bool) (s : Pt toPre γ (χ.box e)) {M : St}
    (g : M → L), res g (comp γ χ e s) =
      comp (γ ∘ up g) (χ.pull g) e (s.pull (up g) _ fun _ h => h)

/-- Change of stage. -/
@[reducible] def Pre.sub (X : Pre.{u} K) (f : L → K) : Pre.{u} L where
  fam := fun x => X.fam (f ∘ x)
  res := fun g _ a => X.res g a
  res_id := fun a => X.res_id a
  res_res := fun g h _ a => X.res_res g h a

/-- Change of stage, with composition. -/
@[reducible] def Fm.sub (X : Fm.{u} K) (f : L → K) : Fm.{u} L where
  toPre := X.toPre.sub f
  comp := fun γ χ e s => X.comp (f ∘ γ) χ e ⟨s.at', s.res⟩
  ext := fun γ χ e s _ g m => X.ext (f ∘ γ) χ e ⟨s.at', s.res⟩ g m
  nat := fun γ χ e s _ g => X.nat (f ∘ γ) χ e ⟨s.at', s.res⟩ g

theorem Fm.sub_id (X : Fm.{u} K) : X.sub id = X := rfl
theorem Fm.sub_sub (X : Fm.{u} K) (f : L → K) (g : M → L) : (X.sub f).sub g = X.sub (f ∘ g) := rfl

/-- A section: a term over the stage. -/
structure Sec (X : Pre.{u} K) where
  val : {L : St} → (x : L → K) → X.fam x
  res : ∀ {L M : St} (f : M → L) (x : L → K), X.res f (val x) = val (x ∘ f)

@[ext] theorem Sec.ext {X : Pre.{u} K} {a b : Sec X} (h : a.val id = b.val id) : a = b := by
  have k : ∀ {L : St} (x : L → K), a.val x = b.val x := fun x =>
    (a.res x id).symm.trans ((congrArg (X.res x) h).trans (b.res x id))
  rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
  obtain rfl : @a = @b := by funext L x; exact k x
  rfl

/-- Change of stage for sections. -/
@[reducible] def Sec.sub {X : Pre.{u} K} (a : Sec X) (f : L → K) : Sec (X.sub f) where
  val := fun x => a.val (f ∘ x)
  res := fun g x => a.res g (f ∘ x)

/-- The section of an element. -/
@[reducible] def Pre.sec (X : Pre.{u} K) {f : L → K} (u : X.fam f) : Sec (X.sub f) where
  val := fun x => X.res x u
  res := fun g x => X.res_res x g u

theorem Pre.sec_id (X : Pre.{u} K) {f : L → K} (u : X.fam f) : (X.sec u).val id = u := X.res_id u

theorem Sec.sec_val {X : Pre.{u} K} (a : Sec X) (f : L → K) : X.sec (a.val f) = a.sub f :=
  Sec.ext (X.res_id _)

theorem Pre.sec_sub (X : Pre.{u} K) {f : L → K} (u : X.fam f) (g : M → L) :
    X.sec (X.res g u) = (X.sec u).sub g := Sec.ext (X.res_id _)

/-! ## Filling -/

theorem Pt.at_congr {X : Pre.{u} K} {γ : L → K} {ψ : Sieve L} (s : Pt X γ ψ) {f g : M → L}
    (h : f = g) (m) (m') : HEq (s.at' f m) (s.at' g m') := by subst h; rfl

namespace Fm
variable (X : Fm.{u} K)

theorem comp_congr {γ : St.dbl L → K} {χ χ' : Sieve L} {e : Bool} {s : Pt X.toPre γ (χ.box e)}
    {s' : Pt X.toPre γ (χ'.box e)} (h : ∀ {M : St} (f : M → L), χ'.mem f ↔ χ.mem f)
    (hs : ∀ {M : St} (f : M → St.dbl L) (i) (j), s'.at' f i = s.at' f j) :
    X.comp γ χ e s = X.comp γ χ' e s' := by
  obtain rfl : χ' = χ := Sieve.ext (by funext M f; exact propext (h f))
  rw [show s' = s from Pt.ext fun f m => hs f m m]

theorem nat' {γ : St.dbl L → K} {χ : Sieve L} {e : Bool} {s : Pt X.toPre γ (χ.box e)} (g : M → L)
    {χ' : Sieve M} {s' : Pt X.toPre (γ ∘ up g) (χ'.box e)}
    (h : ∀ {N : St} (f : N → M), χ'.mem f ↔ χ.mem (g ∘ f))
    (hs : ∀ {N : St} (f : N → St.dbl M) (i) (j), s'.at' f i = s.at' (up g ∘ f) j) :
    X.res g (X.comp γ χ e s) = X.comp (γ ∘ up g) χ' e s' :=
  (X.nat γ χ e s g).trans (X.comp_congr (s := s.pull (up g) _ fun _ h => h) h fun f i j => hs f i j)

/-- The line of a composite. -/
def fill (γ : St.dbl L → K) (χ : Sieve L) (e : Bool) (s : Pt X.toPre γ (χ.box e)) : X.fam γ :=
  cast (congrArg (fun f => X.fam (γ ∘ f)) (Fib.conn_side e id))
    (X.comp (γ ∘ Fib.conn e) (χ.box e) e (s.pull (Fib.conn e) _ fun _ => Fib.conn_mem))

theorem fill_ext (γ : St.dbl L → K) (χ : Sieve L) (e : Bool) (s : Pt X.toPre γ (χ.box e))
    (f : M → St.dbl L) (m) : X.res f (X.fill γ χ e s) = s.at' f m := by
  cases e
  · exact X.ext _ _ false _ f m
  · exact X.ext _ _ true _ f m

theorem fill_nat {γ : St.dbl L → K} {χ : Sieve L} {e : Bool} {s : Pt X.toPre γ (χ.box e)}
    (g : M → L) {χ' : Sieve M} {s' : Pt X.toPre (γ ∘ up g) (χ'.box e)}
    (h : ∀ {N : St} (f : N → M), χ'.mem f ↔ χ.mem (g ∘ f))
    (hs : ∀ {N : St} (f : N → St.dbl M) (i) (j), s'.at' f i = s.at' (up g ∘ f) j) :
    X.res (up g) (X.fill γ χ e s) = X.fill (γ ∘ up g) χ' e s' := by
  cases e
  · exact X.nat' (up g) (fun f => or_congr (h _) Iff.rfl) fun f i j => hs _ _ _
  · exact X.nat' (up g) (fun f => or_congr (h _) Iff.rfl) fun f i j => hs _ _ _

theorem comp_heq {γ γ' : St.dbl L → K} (hγ : γ = γ') {χ χ' : Sieve L} {e : Bool}
    {s : Pt X.toPre γ (χ.box e)} {s' : Pt X.toPre γ' (χ'.box e)}
    (h : ∀ {M : St} (f : M → L), χ'.mem f ↔ χ.mem f)
    (hs : ∀ {M : St} (f : M → St.dbl L) (i) (j), HEq (s'.at' f i) (s.at' f j)) :
    HEq (X.comp γ χ e s) (X.comp γ' χ' e s') := by
  subst hγ; exact heq_of_eq (X.comp_congr h fun f i j => eq_of_heq (hs f i j))

theorem fill_end (γ : St.dbl L → K) (χ : Sieve L) (e : Bool) (s : Pt X.toPre γ (χ.box e)) :
    X.res (side (!e) id) (X.fill γ χ e s) = X.comp γ χ e s := by
  have E : ∀ e : Bool, Fib.conn (K := L) e ∘ up (side (!e) id) = id := fun e => by
    funext x; rcases x with ⟨x, i⟩; cases e <;> cases i <;> rfl
  cases e
  · refine eq_of_heq ((heq_of_eq (X.nat (γ ∘ Fib.conn false) _ false _ (side true id))).trans
      (X.comp_heq (congrArg (γ ∘ ·) (E false)) (fun {N} f => ⟨Or.inl, fun h => ?_⟩)
        fun f i j => ?_))
    · exact h.resolve_right fun h => Bool.false_ne_true (h N.elt).symm
    · exact s.at_congr (congrArg (· ∘ f) (E false)).symm _ _
  · refine eq_of_heq ((heq_of_eq (X.nat (γ ∘ Fib.conn true) _ true _ (side false id))).trans
      (X.comp_heq (congrArg (γ ∘ ·) (E true)) (fun {N} f => ⟨Or.inl, fun h => ?_⟩)
        fun f i j => ?_))
    · exact h.resolve_right fun h => Bool.false_ne_true (h N.elt)
    · exact s.at_congr (congrArg (· ∘ f) (E true)).symm _ _

end Fm

/-! ## Change of the point, and joined partial elements -/

/-- Change of the point along an equation. -/
def Pre.tp (X : Pre.{u} K) {x y : L → K} (h : x = y) (a : X.fam x) : X.fam y :=
    cast (congrArg X.fam h) a

theorem Pre.res_tp (X : Pre.{u} K) {x y : L → K} (h : x = y) (f : M → L) (a : X.fam x) :
    X.res f (X.tp h a) = X.tp (congrArg (· ∘ f) h) (X.res f a) := by subst h; rfl

theorem Pre.tp_tp (X : Pre.{u} K) {x y z : L → K} (h : x = y) (h' : y = z) (a : X.fam x) :
    X.tp h' (X.tp h a) = X.tp (h.trans h') a := by subst h; rfl

theorem Pre.res_congr (X : Pre.{u} K) {x : L → K} {f g : M → L} (h : f = g) (a : X.fam x) :
    X.res g a = X.tp (congrArg (x ∘ ·) h) (X.res f a) := by subst h; rfl

theorem Sec.val_congr {X : Pre.{u} K} (a : Sec X) {x y : L → K} (h : x = y) :
    a.val y = X.tp h (a.val x) := by subst h; rfl

theorem Pt.at_tp {X : Pre.{u} K} {γ : L → K} {ψ : Sieve L} (s : Pt X γ ψ) {f g : M → L}
    (h : f = g) (m) (m') : s.at' g m' = X.tp (congrArg (γ ∘ ·) h) (s.at' f m) := by subst h; rfl

open Classical in
/-- Two partial elements that agree. -/
noncomputable def Pt.or {X : Pre.{u} K} {γ : L → K} {ψ χ : Sieve L} (s : Pt X γ ψ) (t : Pt X γ χ)
    (h : ∀ {M : St} (f : M → L) (m : ψ.mem f) (m' : χ.mem f), s.at' f m = t.at' f m') :
    Pt X γ (ψ.or χ) where
  at' := fun f m => if l : ψ.mem f then s.at' f l else t.at' f (m.resolve_left l)
  res := fun f g m m' => by
    by_cases i : ψ.mem f
    · rw [dif_pos i, dif_pos (ψ.comp g i)]; exact s.res ..
    · rw [dif_neg i]
      have j := t.res f g (m.resolve_left i) (χ.comp g (m.resolve_left i))
      by_cases i' : ψ.mem (f ∘ g)
      · rw [dif_pos i', j]; exact (h _ i' _).symm
      · rw [dif_neg i']; exact j

section
variable {X : Pre.{u} K} {γ : L → K} {ψ χ : Sieve L} (s : Pt X γ ψ) (t : Pt X γ χ) (h)

theorem Pt.or_left (f : M → L) (m : ψ.mem f) (m') : (s.or t h).at' f m' = s.at' f m := dif_pos m

theorem Pt.or_right (f : M → L) (m : χ.mem f) (m') : (s.or t h).at' f m' = t.at' f m := by
  by_cases i : ψ.mem f
  · exact (dif_pos i).trans (h f i m)
  · exact dif_neg i
end

/-- A total element as a partial one. -/
def Pt.of {X : Pre.{u} K} {γ : L → K} (a : X.fam γ) (ψ : Sieve L) : Pt X γ ψ where
  at' := fun f _ => X.res f a
  res := fun f g _ _ => X.res_res f g a

theorem side_eq {i : Bool} {f : M → St.dbl L} (m : (Sieve.at i).mem f) : side i id ∘ pr ∘ f = f :=
  funext fun l => Prod.ext rfl (m l).symm

/-- An element over one side of a line. -/
def Pt.side {X : Pre.{u} K} {γ : St.dbl L → K} {i : Bool} (a : X.fam (γ ∘ Corner.side i id)) :
    Pt X γ (.at i) where
  at' := fun f m => X.tp (congrArg (γ ∘ ·) (side_eq m)) (X.res (pr ∘ f) a)
  res := fun f g m m' => by rw [X.res_tp, X.res_res]; rfl

/-! ## Transport -/

variable (Z : Fm.{u} (St.dbl K))

/-- The empty open box. -/
def Pt.start {X : Pre.{u} K} {γ : St.dbl L → K} {i : Bool} (a : X.fam (γ ∘ Corner.side i id)) :
    Pt X γ (Sieve.bot.box i) where
  at' := fun f m => (Pt.side a).at' f (m.resolve_left id)
  res := fun _ _ _ _ => (Pt.side a).res _ _ _ _

/-- Transport along a line of types. -/
def Fm.tr (d : Sec (Z.sub (side false id)).toPre) : Sec (Z.sub (side true id)).toPre where
  val := fun x => Z.comp (up x) .bot false (.start (d.val x))
  res := fun f x => Z.nat' f (fun _ => Iff.rfl) fun g i j => by
    have e := d.res f x
    exact congrArg (Z.tp (congrArg (up (x ∘ f) ∘ ·) (side_eq (i.resolve_left id))))
        ((congrArg (Z.res (pr ∘ g)) e.symm).trans (Z.res_res _ _ _))

theorem Fm.tr_sub (d : Sec (Z.sub (side false id)).toPre) (f : L → K) :
    (Z.tr d).sub f = Fm.tr (Z.sub (up f)) (d.sub f) := by
  refine Sec.ext ?_
  refine congrArg (Z.comp _ _ _) ?_
  refine Pt.ext fun g m => ?_
  rfl

/-! ## Paths -/

/-- The paths in `X` from `a` to `b`, without composition. -/
@[reducible] def Pre.path (X : Pre.{u} K) (a b : Sec X) : Pre.{u} K where
  fam := fun {L} x => {p : X.fam (x ∘ pr : St.dbl L → K) //
    X.res (side false id) p = a.val x ∧ X.res (side true id) p = b.val x}
  res := fun f x p => ⟨X.res (up f) p.1,
    (X.res_res _ _ _).trans ((X.res_res (side false id) f p.1).symm.trans
      ((congrArg (X.res f) p.2.1).trans (a.res f x))),
    (X.res_res _ _ _).trans ((X.res_res (side true id) f p.1).symm.trans
      ((congrArg (X.res f) p.2.2).trans (b.res f x)))⟩
  res_id := fun p => Subtype.ext (X.res_id p.1)
  res_res := fun _ _ _ _ => Subtype.ext (X.res_res _ _ _)

/-- Exchange of the last two coordinates. -/
def nu : St.dbl (St.dbl L) → St.dbl L := fun x => (x.1.1, x.2)
/-- The graph of the second coordinate. -/
def gr (f : M → St.dbl (St.dbl L)) : M → St.dbl M := fun m => (m, (f m).1.2)

theorem Pre.res_side (X : Pre.{u} K) {x : L → K} (p : X.fam (x ∘ pr : St.dbl L → K)) (e : Bool)
    (f : M → St.dbl L) (m : (Sieve.at e).mem f) (a : X.fam x)
    (h : X.res (side e id) p = a) : X.res f p = X.res (pr ∘ f) a := by
  subst h
  exact (X.res_congr (side_eq m) p).trans (X.res_res (side e id) (pr ∘ f) p).symm

namespace IdComp
variable (X : Fm.{u} K) (a b : Sec X.toPre) {γ : St.dbl L → K} {χ : Sieve L} {e : Bool}
variable (s : Pt (X.toPre.path a b) γ (χ.box e))

/-- The given paths. -/
def P₁ : Pt X.toPre (γ ∘ nu) ((χ.box e).pull nu) where
  at' := fun f m => X.res (gr f) (s.at' (nu ∘ f) m).1
  res := fun f g m m' => by
    have E := congrArg Subtype.val (s.res (nu ∘ f) g m m')
    refine (X.res_res _ _ _).trans (Eq.trans ?_ (congrArg (X.res (gr (f ∘ g))) E))
    exact (X.res_res (up g) (gr (f ∘ g)) (s.at' (nu ∘ f) m).1).symm

/-- The ends. -/
def P₂ : Pt X.toPre (γ ∘ nu : St.dbl (St.dbl L) → K) ((Sieve.at false).pull pr) where
  at' := fun f _ => a.val (γ ∘ nu ∘ f)
  res := fun _ g _ _ => a.res g _

/-- The other end. -/
def P₃ : Pt X.toPre (γ ∘ nu : St.dbl (St.dbl L) → K) ((Sieve.at true).pull pr) where
  at' := fun f _ => b.val (γ ∘ nu ∘ f)
  res := fun _ g _ _ => b.res g _

theorem A₂₃ (f : M → St.dbl (St.dbl L)) (m : ((Sieve.at false).pull pr).mem f)
    (m' : ((Sieve.at true).pull pr).mem f) : (P₂ X a (γ := γ)).at' f m = (P₃ X b).at' f m' :=
  absurd ((m M.elt).symm.trans (m' M.elt)) Bool.false_ne_true

theorem A₁ (f : M → St.dbl (St.dbl L)) (m : ((χ.box e).pull nu).mem f)
    (m' : (((Sieve.at false).pull pr).or ((Sieve.at true).pull pr)).mem f) :
    (P₁ X a b s).at' f m = ((P₂ X a).or (P₃ X b) (A₂₃ X a b)).at' f m' := by
  have p := (s.at' (nu ∘ f) m).2
  rcases m' with i | i
  · refine (X.res_side _ false (gr f) i _ p.1).trans ?_
    exact (X.res_id _).trans (Pt.or_left _ _ (A₂₃ X a b) f i _).symm
  · refine (X.res_side _ true (gr f) i _ p.2).trans ?_
    exact (X.res_id _).trans (Pt.or_right _ _ (A₂₃ X a b) f i _).symm

/-- Where the square is given. -/
def psi (χ : Sieve L) : Sieve (St.dbl L) := (χ.pull pr).or ((Sieve.at false).or (.at true))

theorem psi_mem {f : M → St.dbl (St.dbl L)} (m : ((psi χ).box e).mem f) :
    (((χ.box e).pull nu).or (((Sieve.at false).pull pr).or ((Sieve.at true).pull pr))).mem f := by
  rcases m with (m | m | m) | m
  · exact Or.inl (Or.inl m)
  · exact Or.inr (Or.inl m)
  · exact Or.inr (Or.inr m)
  · exact Or.inl (Or.inr m)

/-- The data of the composite. -/
noncomputable def P : Pt X.toPre (γ ∘ nu) ((psi χ).box e) :=
  ((P₁ X a b s).or ((P₂ X a).or (P₃ X b) (A₂₃ X a b)) (A₁ X a b s)).pull id _ fun _ => psi_mem

theorem at₁ (f : M → St.dbl (St.dbl L)) (m : ((χ.box e).pull nu).mem f) (m') :
    (P X a b s).at' f m' = (P₁ X a b s).at' f m := Pt.or_left _ _ (A₁ X a b s) f m (psi_mem m')

theorem at₂ (f : M → St.dbl (St.dbl L)) (m : ((Sieve.at false).pull pr).mem f) (m') :
    (P X a b s).at' f m' = a.val (γ ∘ nu ∘ f) := by
  have i : (((Sieve.at false).pull pr).or ((Sieve.at true).pull pr)).mem f := Or.inl m
  exact (Pt.or_right _ _ (A₁ X a b s) f i (psi_mem m')).trans
    (Pt.or_left _ _ (A₂₃ X a b) f m i)

theorem at₃ (f : M → St.dbl (St.dbl L)) (m : ((Sieve.at true).pull pr).mem f) (m') :
    (P X a b s).at' f m' = b.val (γ ∘ nu ∘ f) := by
  have i : (((Sieve.at false).pull pr).or ((Sieve.at true).pull pr)).mem f := Or.inr m
  exact (Pt.or_right _ _ (A₁ X a b s) f i (psi_mem m')).trans
    (Pt.or_right _ _ (A₂₃ X a b) f m i)

/-- The composite. -/
noncomputable def out : (X.toPre.path a b).fam (γ ∘ side (!e) id) :=
  ⟨X.comp (γ ∘ nu) (psi χ) e (P X a b s), by
    have m : (psi χ).mem (side false id) := Or.inr (Or.inl fun _ => rfl)
    exact (X.ext _ _ _ _ (side false id) m).trans (at₂ X a b s _ (fun _ => rfl) _), by
    have m : (psi χ).mem (side true id) := Or.inr (Or.inr fun _ => rfl)
    exact (X.ext _ _ _ _ (side true id) m).trans (at₃ X a b s _ (fun _ => rfl) _)⟩

end IdComp

/-- **The type of paths.** -/
noncomputable def Fm.path (X : Fm.{u} K) (a b : Sec X.toPre) : Fm.{u} K where
  toPre := X.toPre.path a b
  comp := fun γ χ e s => IdComp.out X a b s
  ext := fun γ χ e s M f m => Subtype.ext <| by
    have m₁ : (IdComp.psi χ).mem (up f) := Or.inl (χ.comp pr m)
    have m₂ : ((χ.box e).pull nu).mem (side (!e) (up f)) := Or.inl (χ.comp pr m)
    refine (X.ext _ _ _ _ (up f) m₁).trans ((IdComp.at₁ X a b s _ m₂ _).trans ?_)
    have m₃ : (χ.box e).mem (side (!e) f) := Or.inl m
    have E := congrArg Subtype.val (s.res (side (!e) f) pr m₃ m₂)
    refine (congrArg (X.res (gr (side (!e) (up f)))) E).symm.trans ?_
    exact (X.res_res _ _ _).trans (X.res_id _)
  nat := fun γ χ e s M g => Subtype.ext <| X.nat' (up g) (fun _ => Iff.rfl) fun f i j => by
    rcases IdComp.psi_mem i with m | m | m
    · exact (IdComp.at₁ X a b _ f m i).trans (IdComp.at₁ X a b s (up (up g) ∘ f) m j).symm
    · exact (IdComp.at₂ X a b _ f m i).trans (IdComp.at₂ X a b s (up (up g) ∘ f) m j).symm
    · exact (IdComp.at₃ X a b _ f m i).trans (IdComp.at₃ X a b s (up (up g) ∘ f) m j).symm

theorem Fm.path_sub (X : Fm.{u} K) (a b : Sec X.toPre) (f : L → K) :
    (X.path a b).sub f = (X.sub f).path (a.sub f) (b.sub f) := rfl

end ComputationalPaths.DependentPath.Corner
