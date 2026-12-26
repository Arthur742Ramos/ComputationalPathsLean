/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Sizes

/-!
# Laws of transport, and the line of a path

* `Fm.trm`: the path from the transport along a line to the values of a section over the line.
* `kon`: the constant path.  `line p` is the section over the line that a path `p` gives, with the
  right ends (`line_left`, `line_right`), and `ofLine` is its inverse (`line_ofLine`).
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

namespace Trp
variable (Z : Fm.{u} (St.dbl K)) (z : Sec Z.toPre) (x : L → K)

/-- The lift of the start. -/
def lft : Z.fam (up x) := Z.lift (up x) false (z.val (up x ∘ side false id))

theorem lft_nat (f : M → L) : Z.res (up f) (lft Z z x) = lft Z z (x ∘ f) :=
  Z.lift_nat (up x) false _ f _ (z.res f (up x ∘ side false id)).symm

theorem lft_start (f : M → St.dbl L) (m : (Sieve.at false).mem f) :
    Z.res f (lft Z z x) = z.val (up x ∘ f) := by
  have m' : (Sieve.bot.box false).mem f := Or.inr m
  refine (Z.fill_ext (up x) .bot false _ f m').trans ?_
  refine Eq.trans ?_ (z.val_congr (congrArg (up x ∘ ·) (side_eq m))).symm
  exact congrArg (Z.tp _) (z.res (pr ∘ f) (up x ∘ side false id))

theorem lft_end : Z.res (side true id) (lft Z z x) = (Z.tr (z.sub (side false id))).val x :=
  Z.fill_end (up x) .bot false _

/-- The lift, where the second coordinate is `false`. -/
def A : Pt Z.toPre (up (x ∘ pr) : St.dbl (St.dbl L) → St.dbl K) ((Sieve.at false).pull pr) where
  at' := fun f _ => Z.res (nu ∘ f) (lft Z z x)
  res := fun f g _ _ => Z.res_res (nu ∘ f) g _

/-- The section elsewhere. -/
def B (ψ : Sieve (St.dbl (St.dbl L))) :
    Pt Z.toPre (up (x ∘ pr) : St.dbl (St.dbl L) → St.dbl K) ψ where
  at' := fun f _ => z.val (up (x ∘ pr) ∘ f)
  res := fun _ g _ _ => z.res g _

theorem AB (f : M → St.dbl (St.dbl L)) (m : ((Sieve.at false).pull pr).mem f)
    (m' : (((Sieve.at true).pull pr).or (.at false)).mem f) :
    (A Z z x).at' f m = (B Z z x _).at' f m' := by
  rcases m' with m' | m'
  · exact absurd ((m M.elt).symm.trans (m' M.elt)) Bool.false_ne_true
  · exact lft_start Z z x (nu ∘ f) m'

/-- The ends of the second coordinate. -/
def ends : Sieve (St.dbl L) := (Sieve.at false).or (.at true)

theorem ends_mem {f : M → St.dbl (St.dbl L)} (m : ((ends (L := L)).box false).mem f) :
    (((Sieve.at false).pull pr).or (((Sieve.at true).pull pr).or (.at false))).mem f := by
  rcases m with (m | m) | m
  · exact Or.inl m
  · exact Or.inr (Or.inl m)
  · exact Or.inr (Or.inr m)

/-- The data of the line: the transport at one end and the section at the other. -/
noncomputable def P : Pt Z.toPre (up (x ∘ pr) : St.dbl (St.dbl L) → St.dbl K)
    ((ends (L := L)).box false) :=
  ((A Z z x).or (B Z z x _) (AB Z z x)).pull id _ fun _ => ends_mem

theorem P_left (f : M → St.dbl (St.dbl L)) (m : ((Sieve.at false).pull pr).mem f) (m') :
    (P Z z x).at' f m' = Z.res (nu ∘ f) (lft Z z x) :=
  Pt.or_left _ _ (AB Z z x) f m (ends_mem m')

theorem P_right (f : M → St.dbl (St.dbl L))
    (m : (((Sieve.at true).pull pr).or (.at false)).mem f) (m') :
    (P Z z x).at' f m' = z.val (up (x ∘ pr) ∘ f) :=
  Pt.or_right _ _ (AB Z z x) f m (ends_mem m')

end Trp

/-- **A section over a line of types connects the transport of its start with its end.** -/
noncomputable def Fm.trp (Z : Fm.{u} (St.dbl K)) (z : Sec Z.toPre) :
    Sec ((Z.sub (side true id)).path (Z.tr (z.sub (side false id)))
    (z.sub (side true id))).toPre where
  val := fun {L} x => ⟨Z.comp (up (x ∘ pr)) Trp.ends false (Trp.P Z z x), by
    have m : (Trp.ends).mem (side (K := L) false id) := Or.inl fun _ => rfl
    refine (Z.ext _ _ _ _ (side false id) m).trans ?_
    exact (Trp.P_left Z z x _ (fun _ => rfl) _).trans (Trp.lft_end Z z x), by
    have m : (Trp.ends).mem (side (K := L) true id) := Or.inr fun _ => rfl
    refine (Z.ext _ _ _ _ (side true id) m).trans ?_
    have m' : (((Sieve.at true).pull pr).or (.at false)).mem
      (side true (side (K := L) true id)) := Or.inl fun _ => rfl
    exact Trp.P_right Z z x _ m' _⟩
  res := fun f x => Subtype.ext <| Z.nat' (up f) (fun _ => Iff.rfl) fun g i j => by
    rcases Trp.ends_mem i with m | m
    · refine (Trp.P_left Z z (x ∘ f) g m i).trans (Eq.trans ?_
        (Trp.P_left Z z x (up (up f) ∘ g) m j).symm)
      exact (congrArg (Z.res (nu ∘ g)) (Trp.lft_nat Z z x f)).symm.trans (Z.res_res _ _ _)
    · exact (Trp.P_right Z z (x ∘ f) g m i).trans
        (Trp.P_right Z z x (up (up f) ∘ g) m j).symm

theorem Fm.trp_sub (Z : Fm.{u} (St.dbl K)) (z : Sec Z.toPre) (f : L → K) :
    (Z.trp z).sub f = (Z.sub (up f)).trp (z.sub (up f)) := rfl
theorem Fm.tr_sub' (Z : Fm.{u} (St.dbl K)) (d : Sec (Z.sub (side false id)).toPre) (f : L → K) :
    (Z.tr d).sub f = Fm.tr (Z.sub (up f)) (d.sub f) := rfl

/-! ## Constant paths and the line of a path -/

/-- The graph of the last coordinate. -/
def gr₀ (f : M → St.dbl L) : M → St.dbl M := fun m => (m, (f m).2)

section
variable {X : Fm.{u} K} {a b : Sec X.toPre}

/-- The constant path. -/
def konst (a : Sec X.toPre) : Sec (X.path a a).toPre where
  val := fun x => ⟨a.val (x ∘ pr), a.res _ _, a.res _ _⟩
  res := fun _ _ => Subtype.ext (a.res _ _)

/-- The path as a section over the line. -/
def line (p : Sec (X.path a b).toPre) : Sec (X.sub (pr : St.dbl K → K)).toPre where
  val := fun {L} x => X.res (gr₀ x) (p.val (pr ∘ x)).1
  res := fun f x => by
    have E := congrArg Subtype.val (p.res f (pr ∘ x))
    refine (X.res_res _ _ _).trans (Eq.trans ?_ (congrArg (X.res (gr₀ (x ∘ f))) E))
    exact (X.res_res (up f) (gr₀ (x ∘ f)) (p.val (pr ∘ x)).1).symm

theorem line_left (p : Sec (X.path a b).toPre) : (line p).sub (side false id) = a :=
  Sec.ext (p.val id).2.1

theorem line_right (p : Sec (X.path a b).toPre) : (line p).sub (side true id) = b :=
  Sec.ext (p.val id).2.2

theorem line_const (a : Sec X.toPre) : line (konst a) = a.sub pr :=
  Sec.ext (a.res _ _)

/-- A path from a line. -/
def ofLine (l : Sec (X.sub (pr : St.dbl K → K)).toPre) (h : l.sub (side false id) = a)
    (h' : l.sub (side true id) = b) : Sec (X.path a b).toPre where
  val := fun x => ⟨l.val (up x), by subst h; exact l.res _ _, by subst h'; exact l.res _ _⟩
  res := fun f x => Subtype.ext (l.res (up f) (up x))

theorem line_ofLine (l : Sec (X.sub (pr : St.dbl K → K)).toPre) (h) (h') :
    line (ofLine (a := a) (b := b) l h h') = l := Sec.ext (l.res _ _)

theorem ofLine_line (p : Sec (X.path a b).toPre) :
    ofLine (line p) (line_left p) (line_right p) = p := by
  refine Sec.ext (Subtype.ext ?_)
  have E := congrArg Subtype.val (p.res pr (id : K → K))
  refine (congrArg (X.res (gr₀ id)) E).symm.trans ?_
  exact (X.res_res _ _ _).trans (X.res_id (p.val id).1)
end

end ComputationalPaths.DependentPath.Corner
