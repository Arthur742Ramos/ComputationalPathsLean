/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Glue

/-!
# Composition in a glued type

If `T` and `P` have composition and the map `w` has trivial fibres, then `Glue w` has composition
(`Fib.glue`).  The composite is first taken in `P` (`GlueFib.a₁`).  Where the whole line is in the
part with `T`, there is a composite in `T` as well.  The fibres give a point of `T` for the first
one, with a path in `P` that corrects it (`GlueFib.b₁`).

The composite extends the given box (`GlueFib.compG_ext`) and is stable under change of stage
(`GlueFib.compG_nat`).
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St} {Γ : Psh.{v}} {Φ : Sub Γ} {T : Ty.{u} Φ.psh} {P : Ty.{u} Γ}
variable {w : Map T (P.sub Φ.incl)}

/-- Only on a smaller sieve. -/
def Part.mono {A : Ty.{u} Γ} {γ : Γ.obj K} {ψ : Sieve K} (s : Part A γ ψ) (ψ' : Sieve K)
    (h : ∀ {M : St} (f : M → K), ψ'.mem f → ψ.mem f) : Part A γ ψ' :=
  s.pull id (Γ.res_id _).symm ψ' h

theorem GlueEl.at'_res {γ : Γ.obj K} (a : GlueEl w γ) (f : L → K) {δ : Γ.obj L}
    (h : δ = Γ.res f γ) (g : M → L) {ε : Φ.psh.obj M} (l : ε.1 = Γ.res g δ)
    (l' : ε.1 = Γ.res (f ∘ g) γ) : ((Glue w).res f h a).at' g l = a.at' (f ∘ g) l' := by
  rcases ε with ⟨ε, j⟩
  cases l
  exact GlueEl.at'_rfl ..

theorem GlueEl.at'_congr {γ : Γ.obj K} (a : GlueEl w γ) {f f' : L → K} (h : f = f')
    {ε : Φ.psh.obj L} (l l') : a.at' f (δ := ε) l = a.at' f' l' := by cases h; rfl

namespace GlueFib

variable (hT : Fib T) (hP : Fib P) (tw : Triv (Fibre w))
variable (γ : Γ.obj (St.dbl K)) (χ : Sieve K) (e : Bool) (s : Part (Glue w) γ (χ.box e))

/-- The elements of `P`. -/
def sB : Part P γ (χ.box e) where
  val := fun f m _ l => (s.val f m l).base
  res := fun f g m m' _ _ k l n => congrArg GlueEl.base (s.res f g m m' k l n)

variable {γ χ e s}

theorem at_val {f : L → St.dbl K} {m} {δ : Γ.obj L} (k : δ = Γ.res f γ) (g : M → L)
    {ε : Φ.psh.obj M} (l : ε.1 = Γ.res g δ) {δ' : Γ.obj N} (g' : M → N) (f' : N → St.dbl K)
    (m' : (χ.box e).mem f') (h : f ∘ g = f' ∘ g') (k' : δ' = Γ.res f' γ) (l' : ε.1 = Γ.res g' δ') :
    (s.val f m k).at' g l = (s.val f' m' k').at' g' l' := by
  have a := congrArg (fun a => GlueEl.at' a id ((Γ.res_id _).symm))
    (s.res f g m ((χ.box e).comp g m) k l (l.trans ((congrArg _ k).trans (Γ.res_res ..))))
  have b := congrArg (fun a => GlueEl.at' a id ((Γ.res_id _).symm))
    (s.res f' g' m' ((χ.box e).comp g' m') k' l' (l'.trans ((congrArg _ k').trans (Γ.res_res ..))))
  refine ((GlueEl.at'_res _ g l id _ l).symm.trans a).trans
    (Eq.trans ?_ ((GlueEl.at'_res _ g' l' id _ l').symm.trans b).symm)
  rw [s.val_congr h]

variable (s)

section
variable (f : M → K) (hΦ : Φ.mem (Γ.res (up f) γ))

/-- The elements of `T` over a line in the part. -/
def sT : Part T (⟨Γ.res (up f) γ, hΦ⟩ : Φ.psh.obj (St.dbl M)) ((χ.pull f).box e) where
  val := fun g m δ l => (s.val (up f ∘ g) m (δ := δ.1)
    ((congrArg Subtype.val l).trans (Γ.res_res ..))).at' id (Γ.res_id _).symm
  res := fun g g' m m' _ _ k l n => by
    refine (GlueEl.res_at' _ id g' _ l (congrArg Subtype.val l)).trans ?_
    exact at_val (s := s) (f := up f ∘ g) _ g' _ id (up f ∘ g ∘ g') m' rfl _ _

theorem sT_comm (g : L → St.dbl M) (m) {δ : Φ.psh.obj L} (l) (l') :
    w.map ((sT s f hΦ).val g m (δ := δ) l) = (sB γ χ e s).val (up f ∘ g) m l' :=
  (GlueEl.map_at' _ id (Γ.res_id _).symm).trans (P.res_id _ (Γ.res_id _).symm)

/-- The lift to `T` over the line. -/
def tF : T.fam (⟨Γ.res (up f) γ, hΦ⟩ : Φ.psh.obj (St.dbl M)) :=
  hT.fill _ (χ.pull f) e (sT s f hΦ)

/-- The other end of the lift. -/
def tE {z : Φ.psh.obj M} (h : z.1 = Γ.res (side (!e) f) γ) : T.fam z :=
  hT.comp (⟨Γ.res (up f) γ, hΦ⟩ : Φ.psh.obj (St.dbl M)) (χ.pull f) e (sT s f hΦ)
    (Subtype.ext (h.trans (Γ.res_res (up f) (side (!e) id) γ).symm))

/-- The line in `P`. -/
def aF : P.fam γ := hP.fill γ χ e (sB γ χ e s)

/-- The first and the last coordinate. -/
def nu : St.dbl (St.dbl M) → St.dbl M := fun x => (x.1.1, x.2)

/-- The square over `f` that is constant in the middle coordinate. -/
def mu (f : M → K) : St.dbl (St.dbl M) → St.dbl K := fun x => (f x.1.1, x.2)

variable (χ e) in

/-- Where the path from the value of `tE` to the end of `aF` is given: at its ends, and where the
box is given. -/
def xi (f : M → K) : Sieve (St.dbl M) := (Sieve.at false).or (((χ.pull f).pull pr).or (.at true))

theorem sW_agree (g : L → St.dbl (St.dbl M)) (m : ((Sieve.at false).pull pr).mem g)
    (m' : ((((χ.pull f).pull pr).or (.at true)).box e).mem g) :
    (Part.of (P.res nu (Γ.res_res (up f) nu γ).symm (w.map (tF hT s f hΦ)))
      ((Sieve.at false).pull pr)).val g m rfl =
    (Part.of (P.res (mu f) rfl (aF hP s)) ((((χ.pull f).pull pr).or (.at true)).box e)).val
      g m' rfl := by
  have key (m : ((χ.pull f).box e).mem (nu ∘ g)) :
      P.res (nu ∘ g) (δ := Γ.res g (Γ.res (mu f) γ))
          ((Γ.res_res ..).trans (Γ.res_res (up f) (nu ∘ g) γ).symm)
        (w.map (tF hT s f hΦ)) = P.res (mu f ∘ g) (Γ.res_res ..) (aF hP s) := by
    have hz : Φ.mem (Γ.res g (Γ.res (mu f) γ)) := by
      rw [Γ.res_res]; have := Φ.res (nu ∘ g) hΦ; rwa [Γ.res_res] at this
    refine (w.nat (γ := ⟨Γ.res (up f) γ, hΦ⟩) (nu ∘ g)
        (δ := ⟨Γ.res g (Γ.res (mu f) γ), hz⟩) (Subtype.ext
      ((Γ.res_res ..).trans (Γ.res_res (up f) (nu ∘ g) γ).symm)) (tF hT s f hΦ)).symm.trans ?_
    exact (congrArg w.map (hT.fill_ext _ _ _ _ _ m _)).trans
      ((sT_comm s f hΦ _ m _ (Γ.res_res ..)).trans (hP.fill_ext _ χ e _ (mu f ∘ g) m _).symm)
  have e₁ := P.res_res nu g (Γ.res_res (up f) nu γ).symm rfl
    ((Γ.res_res ..).trans (Γ.res_res (up f) (nu ∘ g) γ).symm) (w.map (tF hT s f hΦ))
  have e₂ := P.res_res (mu f) g rfl rfl (Γ.res_res ..) (aF hP s)
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  rcases m' with (m' | m') | m'
  · exact key (.inl m')
  · exact absurd ((m (St.elt _)).symm.trans (m' _)) (by decide)
  · exact key (.inr m')

theorem xi_mem {f : M → K} {g : L → St.dbl (St.dbl M)} (m : ((xi χ f).box e).mem g) :
    (((Sieve.at false).pull pr).or ((((χ.pull f).pull pr).or (.at true)).box e)).mem g := by
  rcases m with (m | m) | m
  · exact .inl m
  · exact .inr (.inl m)
  · exact .inr (.inr m)

/-- The data of that path: the value of the lift, and the line in `P`. -/
noncomputable def sW : Part P (Γ.res (mu f) γ) ((xi χ f).box e) :=
  ((Part.of (P.res nu (Γ.res_res (up f) nu γ).symm (w.map (tF hT s f hΦ)))
      ((Sieve.at false).pull pr)).or
    (Part.of (P.res (mu f) rfl (aF hP s)) ((((χ.pull f).pull pr).or (.at true)).box e))
    (sW_agree hT hP s f hΦ)).mono _ fun _ => xi_mem

theorem sW_left (g : L → St.dbl (St.dbl M)) (m : ((Sieve.at false).pull pr).mem g) (m')
    {δ : Γ.obj L} (l) (l') : (sW hT hP s f hΦ).val g m' (δ := δ) l =
      P.res (nu ∘ g) l' (w.map (tF hT s f hΦ)) :=
  (Part.or_left _ _ (sW_agree hT hP s f hΦ) g m (xi_mem m') _).trans (P.res_res ..)

theorem sW_right (g : L → St.dbl (St.dbl M))
    (m : ((((χ.pull f).pull pr).or (.at true)).box e).mem g) (m')
    {δ : Γ.obj L} (l) (l') : (sW hT hP s f hΦ).val g m' (δ := δ) l =
      P.res (mu f ∘ g) l' (aF hP s) :=
  (Part.or_right _ _ (sW_agree hT hP s f hΦ) g m (xi_mem m') _).trans (P.res_res ..)

/-- The path in `P` from the value of `tE` to the end of `aF`. -/
noncomputable def om {δ : Γ.obj (St.dbl M)} (h : δ = Γ.res (side (!e) (f ∘ pr)) γ) : P.fam δ :=
  hP.comp (Γ.res (mu f) γ) (xi χ f) e (sW hT hP s f hΦ)
    (h.trans (Γ.res_res (mu f) (side (!e) id) γ).symm)

theorem om_false {δ : Γ.obj (St.dbl M)} (h : δ = Γ.res (side (!e) (f ∘ pr)) γ)
    {z : Φ.psh.obj M} (k : z.1 = Γ.res (side false id) δ) (l : z.1 = Γ.res (side (!e) f) γ) :
    P.res (side false id) k (om hT hP s f hΦ h) = w.map (tE hT s f hΦ l) := by
  have k' : z.1 = Γ.res (side (!e) id) (Γ.res (up f) γ) := Γ.split (up f) (side (!e) id) l
  have m : ((Sieve.at false).pull pr).mem (side (!e) (side false (id : M → M))) := fun _ => rfl
  have n : (xi χ f).mem (side false (id : M → M)) := Or.inl m
  refine (hP.ext _ _ _ _ _ _ n _ (Γ.split (mu f) (side (!e) (side false id)) l)).trans ?_
  refine (sW_left hT hP s f hΦ (side (!e) (side false id)) m _ _ k').trans ?_
  refine (w.nat (γ := ⟨Γ.res (up f) γ, hΦ⟩) (side (!e) id) (Subtype.ext k') _).symm.trans ?_
  exact congrArg w.map (hT.fill_end _ _ _ _ _)

theorem om_right {δ : Γ.obj (St.dbl M)} (h : δ = Γ.res (side (!e) (f ∘ pr)) γ) (g : L → St.dbl M)
    (m : (((χ.pull f).pull pr).or (.at true)).mem g) {ε : Γ.obj L} (k : ε = Γ.res g δ)
    (l : ε = Γ.res (side (!e) (f ∘ pr ∘ g)) γ) :
    P.res g k (om hT hP s f hΦ h) = P.res (side (!e) (f ∘ pr ∘ g)) l (aF hP s) := by
  have n : (xi χ f).mem g := Or.inr m
  have n' : ((((χ.pull f).pull pr).or (.at true)).box e).mem (side (!e) g) := Or.inl m
  refine (hP.ext _ _ _ _ _ _ n _ (Γ.split (mu f) (side (!e) g) l)).trans ?_
  exact sW_right hT hP s f hΦ (side (!e) g) n' _ _ _

theorem line_mem {f : M → K} (hΦ : Φ.mem (Γ.res (up f) γ)) (g : L → M) :
    Φ.mem (Γ.res (up (f ∘ g)) γ) := by
  have := Φ.res (up g) hΦ; rwa [Γ.res_res] at this

theorem line_eq (g : L → M) : (⟨Γ.res (up (f ∘ g)) γ, line_mem hΦ g⟩ : Φ.psh.obj (St.dbl L)) =
    Φ.psh.res (up g) ⟨Γ.res (up f) γ, hΦ⟩ := Subtype.ext (Γ.res_res (up f) (up g) γ).symm

theorem sT_nat (g : L → M) (h : N → St.dbl L) (i) (j) {η : Φ.psh.obj N} (a) (b) :
    (sT s (f ∘ g) (line_mem hΦ g)).val h i (δ := η) a = (sT s f hΦ).val (up g ∘ h) j b := rfl

theorem tF_nat (g : L → M) : T.res (up g) (line_eq f hΦ g) (tF hT s f hΦ) =
    tF hT s (f ∘ g) (line_mem hΦ g) :=
  hT.fill_nat _ _ _ _ g _ (fun _ => Iff.rfl) fun _ _ _ _ _ _ => rfl

theorem tE_nat (g : L → M) {z : Φ.psh.obj M} (h : z.1 = Γ.res (side (!e) f) γ)
    {z' : Φ.psh.obj L} (k : z' = Φ.psh.res g z) (h' : z'.1 = Γ.res (side (!e) (f ∘ g)) γ) :
    T.res g k (tE hT s f hΦ h) = tE hT s (f ∘ g) (line_mem hΦ g) h' :=
  hT.nat' _ g (line_eq f hΦ g) _ _ (fun _ => Iff.rfl) fun _ _ _ _ _ _ => rfl

theorem om_nat (g : L → M) {δ : Γ.obj (St.dbl M)} (h : δ = Γ.res (side (!e) (f ∘ pr)) γ)
    {δ' : Γ.obj (St.dbl L)} (k : δ' = Γ.res (up g) δ)
    (h' : δ' = Γ.res (side (!e) (f ∘ g ∘ pr)) γ) :
    P.res (up g) k (om hT hP s f hΦ h) = om hT hP s (f ∘ g) (line_mem hΦ g) h' := by
  refine hP.nat' _ (up g) (Γ.res_res (mu f) (up (up g)) γ).symm _ _ (fun _ => Iff.rfl) ?_
  intro N h i j η a b
  have b' : η = Γ.res (mu f ∘ up (up g) ∘ h) γ := Γ.join (mu (f ∘ g)) h a
  by_cases m : ((Sieve.at false).pull pr).mem h
  · have c : η = Γ.res (nu ∘ h) (Γ.res (up (f ∘ g)) γ) := Γ.split (up (f ∘ g)) (nu ∘ h) b'
    have c' : η = Γ.res (nu ∘ up (up g) ∘ h) (Γ.res (up f) γ) :=
      Γ.split (up f) (nu ∘ up (up g) ∘ h) b'
    have mm : ((Sieve.at false).pull pr).mem (up (up g) ∘ h) := m
    refine (sW_left hT hP s (f ∘ g) _ h m _ _ c).trans
      (Eq.trans ?_ (sW_left hT hP s f hΦ (up (up g) ∘ h) mm _ _ c').symm)
    rw [← tF_nat hT s f hΦ g]
    refine (congrArg (P.res (nu ∘ h) c) (w.nat (up g) (line_eq f hΦ g) _)).trans ?_
    exact P.res_res (up g) (nu ∘ h) _ _ _ _
  · have m₁ := (xi_mem i).resolve_left m
    have m₂ : ((((χ.pull f).pull pr).or (.at true)).box e).mem (up (up g) ∘ h) := m₁
    exact (sW_right hT hP s (f ∘ g) _ h m₁ _ _ b').trans
      (sW_right hT hP s f hΦ (up (up g) ∘ h) m₂ _ _ b').symm

end

/-! ### The points of the fibres -/

theorem pr_eq (f : M → K) {z : (tot (P.sub Φ.incl)).obj M} (hz : z.1.1 = Γ.res (side (!e) f) γ) :
    (Φ.psh.res pr z.1).1 = Γ.res (side (!e) (f ∘ pr)) γ :=
  (congrArg (Γ.res pr) hz).trans (Γ.res_res ..)

theorem z_res (f : M → K) {z : (tot (P.sub Φ.incl)).obj M} (hz : z.1.1 = Γ.res (side (!e) f) γ)
    (g : L → M) {z₁ : (tot (P.sub Φ.incl)).obj L} (k : z₁ = (tot (P.sub Φ.incl)).res g z) :
    z₁.1.1 = Γ.res (side (!e) (f ∘ g)) γ :=
  Γ.join (side (!e) f) g ((congrArg (fun x => x.1.1) k).trans (congrArg (Γ.res g) hz))

section
variable (f : M → K) {z : (tot (P.sub Φ.incl)).obj M} (hz : z.1.1 = Γ.res (side (!e) f) γ)
variable (hz' : z.2 = P.res (side (!e) f) hz (aF hP s))
include hz'

/-- Where the whole line is in the part. -/
noncomputable def X₂ (hΦ : Φ.mem (Γ.res (up f) γ)) : FibreEl w z where
  el := tE hT s f hΦ hz
  path := om hT hP s f hΦ (pr_eq f hz)
  left := om_false hT hP s f hΦ _ _ hz
  right := by
    have m : (((χ.pull f).pull pr).or (.at true)).mem (side true (id : M → M)) := .inr fun _ => rfl
    exact (om_right hT hP s f hΦ (pr_eq f hz) (side true id) m _ hz).trans hz'.symm

/-- Where the element is given. -/
def X₁ (m : χ.mem f) : FibreEl w z where
  el := (s.val (side (!e) f) (Or.inl m) hz).at' id (Γ.res_id _).symm
  path := (P.sub Φ.incl).res pr rfl z.2
  left := by
    refine ((P.sub Φ.incl).res_res pr (side false id) _ _ (Φ.psh.res_id _).symm _).trans ?_
    refine ((P.sub Φ.incl).res_id _ _).trans (hz'.trans ?_)
    have m' : (χ.box e).mem (side (!e) f) := Or.inl m
    refine (hP.fill_ext _ _ _ _ _ m' _).trans ?_
    exact ((GlueEl.map_at' _ id (Γ.res_id _).symm).trans (P.res_id _ (Γ.res_id _).symm)).symm
  right := ((P.sub Φ.incl).res_res pr (side true id) _ _ (Φ.psh.res_id _).symm _).trans
    ((P.sub Φ.incl).res_id _ _)

theorem X_agree (m : χ.mem f) (hΦ : Φ.mem (Γ.res (up f) γ)) :
    X₁ (w := w) hP s f hz hz' m = X₂ hT hP s f hz hz' hΦ := by
  refine FibreEl.ext ?_ ?_
  · have h : z.1 = Φ.psh.res (side (!e) id) ⟨Γ.res (up f) γ, hΦ⟩ :=
      Subtype.ext (Γ.split (up f) (side (!e) id) hz)
    have := hT.ext _ (χ.pull f) e (sT s f hΦ) h (id : M → M) m (ε := z.1)
      (Φ.psh.res_id _).symm h
    exact ((T.res_id _ _).symm.trans this).symm
  · have m' : (((χ.pull f).pull pr).or (.at true)).mem (id : St.dbl M → St.dbl M) :=
      .inl (χ.comp pr m)
    have k := om_right hT hP s f hΦ (pr_eq f hz) id m' (Γ.res_id _).symm
      (pr_eq f hz)
    refine Eq.trans ?_ (k.symm.trans (P.res_id _ _))
    change P.res pr _ z.2 = _
    rw [hz']
    exact P.res_res ..

theorem z_res' (g : L → M) {z₁ : (tot (P.sub Φ.incl)).obj L}
    (k : z₁ = (tot (P.sub Φ.incl)).res g z) (h : z₁.1.1 = Γ.res (side (!e) (f ∘ g)) γ) :
    z₁.2 = P.res (side (!e) (f ∘ g)) h (aF hP s) := by
  have k₁ : z₁.1 = Φ.psh.res g z.1 := congrArg Sigma.fst k
  refine (tot_snd k k₁).trans ?_
  rw [hz']
  exact P.res_res ..

theorem X₁_nat (m : χ.mem f) (g : L → M) {z₁ : (tot (P.sub Φ.incl)).obj L}
    (k : z₁ = (tot (P.sub Φ.incl)).res g z) (h h' m') :
    (Fibre w).res g k (X₁ (w := w) hP s f hz hz' m) = X₁ hP s (f ∘ g) (z := z₁) h h' m' := by
  have k₁ : z₁.1 = Φ.psh.res g z.1 := congrArg Sigma.fst k
  refine FibreEl.ext ?_ ?_
  · refine (GlueEl.res_at' _ id g (Γ.res_id _).symm k₁ (congrArg Subtype.val k₁)).trans ?_
    exact at_val (s := s) (f := side (!e) f) _ g _ id (side (!e) (f ∘ g)) (Or.inl m') rfl _
      (Γ.res_id _).symm
  · change P.res (up g) _ (P.res pr _ z.2) = P.res pr _ z₁.2
    rw [tot_snd k k₁]
    refine (P.res_res pr (up g) _ _ ?_ _).trans (P.res_res g pr _ _ ?_ _).symm
    · exact (congrArg (fun x => (Φ.psh.res pr x).1) k₁).trans (Γ.res_res g pr _)
    · exact (congrArg (fun x => (Φ.psh.res pr x).1) k₁).trans (Γ.res_res g pr _)

theorem X₂_nat (hΦ : Φ.mem (Γ.res (up f) γ)) (g : L → M) {z₁ : (tot (P.sub Φ.incl)).obj L}
    (k : z₁ = (tot (P.sub Φ.incl)).res g z) (h h' m') :
    (Fibre w).res g k (X₂ (w := w) hT hP s f hz hz' hΦ) =
      X₂ hT hP s (f ∘ g) (z := z₁) h h' m' := by
  refine FibreEl.ext ?_ ?_
  · exact tE_nat hT s f hΦ g hz _ h
  · exact om_nat hT hP s f hΦ g (pr_eq f hz) _ (pr_eq (f ∘ g) h)

variable (γ χ) in
/-- Where the fibre has a given point. -/
def lam : Sieve K where
  mem := fun f => χ.mem f ∨ Φ.mem (Γ.res (up f) γ)
  comp := fun g h => h.imp (χ.comp g) fun h => line_mem h g

/-- Where the element is given. -/
def XPl : Part (Fibre w) z (χ.pull f) where
  val := fun g m _ l => X₁ hP s (f ∘ g) (z_res f hz g l) (z_res' hP s f hz hz' g l _) m
  res := fun _ _ _ _ _ _ _ _ _ => X₁_nat ..

/-- Where the line is in the part. -/
noncomputable def XPr : Part (Fibre w) z (⟨fun g => Φ.mem (Γ.res (up (f ∘ g)) γ),
      fun g h => line_mem h g⟩ : Sieve M) where
  val := fun g m _ l => X₂ hT hP s (f ∘ g) (z_res f hz g l) (z_res' hP s f hz hz' g l _) m
  res := fun _ _ _ _ _ _ _ _ _ => X₂_nat ..

theorem XP_agree (g : L → M) (m : (χ.pull f).mem g) (m' : Φ.mem (Γ.res (up (f ∘ g)) γ)) :
    (XPl (w := w) hP s f hz hz').val g m rfl = (XPr (w := w) hT hP s f hz hz').val g m' rfl :=
  X_agree hT hP s (f ∘ g) _ (z_res' hP s f hz hz' g rfl _) m m'

/-- The given points. -/
noncomputable def XP : Part (Fibre w) z ((lam (Φ := Φ) γ χ).pull f) :=
  (XPl hP s f hz hz').or (XPr hT hP s f hz hz') (XP_agree hT hP s f hz hz')

theorem XP_left (g : L → M) (m : χ.mem (f ∘ g)) (m') {z₁} (l) :
    (XP (w := w) hT hP s f hz hz').val g m' (δ := z₁) l =
      X₁ hP s (f ∘ g) (z_res f hz g l) (z_res' hP s f hz hz' g l _) m :=
  Part.or_left (XPl hP s f hz hz') (XPr hT hP s f hz hz') (XP_agree hT hP s f hz hz') g m m' l

theorem XP_right (g : L → M) (m : Φ.mem (Γ.res (up (f ∘ g)) γ)) (m') {z₁} (l) :
    (XP (w := w) hT hP s f hz hz').val g m' (δ := z₁) l =
      X₂ hT hP s (f ∘ g) (z_res f hz g l) (z_res' hP s f hz hz' g l _) m :=
  Part.or_right (XPl hP s f hz hz') (XPr hT hP s f hz hz') (XP_agree hT hP s f hz hz') g m m' l

/-- The point of the fibre. -/
noncomputable def pt : FibreEl w z := tw.ext z _ (XP hT hP s f hz hz')

theorem pt_nat (g : L → M) {z₁ : (tot (P.sub Φ.incl)).obj L}
    (k : z₁ = (tot (P.sub Φ.incl)).res g z) (h h') :
    (Fibre w).res g k (pt hT hP tw s f hz hz') = pt hT hP tw s (f ∘ g) (z := z₁) h h' := by
  refine tw.nat' _ g k (fun _ => Iff.rfl) fun g' i j η a b => ?_
  by_cases m : χ.mem (f ∘ g ∘ g')
  · exact (XP_left hT hP s (f ∘ g) h h' g' m _ _).trans
      (XP_left hT hP s f hz hz' (g ∘ g') m _ _).symm
  · have m₁ := i.resolve_left m
    exact (XP_right hT hP s (f ∘ g) h h' g' m₁ _ _).trans
      (XP_right hT hP s f hz hz' (g ∘ g') m₁ _ _).symm

theorem pt_left (m : χ.mem f) : pt hT hP tw s f hz hz' = X₁ hP s f hz hz' m := by
  have h : z = (tot (P.sub Φ.incl)).res id z := ((tot (P.sub Φ.incl)).res_id _).symm
  have m' : ((lam (Φ := Φ) γ χ).pull f).mem (id : M → M) := .inl m
  exact (((Fibre w).res_id _ h).symm.trans (tw.eq _ _ _ id m' h)).trans
    (XP_left hT hP s f hz hz' id m _ _)

theorem pt_right (m : Φ.mem (Γ.res (up f) γ)) :
    pt hT hP tw s f hz hz' = X₂ hT hP s f hz hz' m := by
  have h : z = (tot (P.sub Φ.incl)).res id z := ((tot (P.sub Φ.incl)).res_id _).symm
  have m' : ((lam (Φ := Φ) γ χ).pull f).mem (id : M → M) := .inr m
  exact (((Fibre w).res_id _ h).symm.trans (tw.eq _ _ _ id m' h)).trans
    (XP_right hT hP s f hz hz' id m _ _)

end

/-! ### The composite -/

section
variable {δ : Γ.obj K} (k : δ = Γ.res (side (!e) id) γ)

/-- The point over which the fibre is taken. -/
def zOf (f : L → K) (h : Φ.mem (Γ.res f δ)) : (tot (P.sub Φ.incl)).obj L :=
  ⟨⟨Γ.res f δ, h⟩, P.res (side (!e) f) (Γ.join (side (!e) id) f (congrArg (Γ.res f) k)) (aF hP s)⟩

/-- The point of the fibre. -/
noncomputable def pf (f : L → K) (h : Φ.mem (Γ.res f δ)) : FibreEl w (zOf hP s k f h) :=
  pt hT hP tw s f (Γ.join (side (!e) id) f (congrArg (Γ.res f) k)) rfl

theorem zOf_res (f : L → K) (g : M → L) (h : Φ.mem (Γ.res f δ)) (h' : Φ.mem (Γ.res (f ∘ g) δ)) :
    zOf hP s k (f ∘ g) h' = (tot (P.sub Φ.incl)).res g (zOf hP s k f h) :=
  tot_mk (Subtype.ext (Γ.res_res f g δ).symm) (P.res_res (side (!e) f) g _ _ _ (aF hP s)).symm

theorem pf_nat (f : L → K) (g : M → L) (h : Φ.mem (Γ.res f δ)) (h' : Φ.mem (Γ.res (f ∘ g) δ)) :
    (Fibre w).res g (zOf_res hP s k f g h h') (pf hT hP tw s k f h) = pf hT hP tw s k (f ∘ g) h' :=
  pt_nat ..

/-- The graph of the last coordinate. -/
def gr (g : L → St.dbl K) : L → St.dbl L := fun l => (l, (g l).2)

theorem gr_ix (g : L → St.dbl K) {δ' : Γ.obj L} (l : δ' = Γ.res g (Γ.res pr δ)) :
    δ' = Γ.res (gr g) (Γ.res pr (Γ.res (pr ∘ g) δ)) := by
  rw [l]; simp only [Γ.res_res]; rfl

/-- The path that corrects the end, where there is a point of the fibre. -/
noncomputable def sA : Part P (Γ.res pr δ) ((Φ.sieve δ).pull pr) where
  val := fun g m _ l => P.res (gr g) (gr_ix g l) (pf hT hP tw s k (pr ∘ g) m).path
  res := fun g g' m m' δ' ε a b c => by
    have E := congrArg FibreEl.path (pf_nat hT hP tw s k (pr ∘ g) g' m m')
    refine Eq.trans ?_ (congrArg (P.res (gr (g ∘ g')) (gr_ix (g ∘ g') c)) E)
    exact (P.res_res (gr g) g' _ _ (Γ.join (gr g) g' (b.trans (congrArg _ (gr_ix g a)))) _).trans
      (P.res_res (up g') (gr (g ∘ g')) _ _ _ _).symm

/-- The end before the correction. -/
noncomputable def a₁ : P.fam δ := P.res (side (!e) id) k (aF hP s)

theorem sF_agree (g : L → St.dbl K) (m : ((Φ.sieve δ).pull pr).mem g)
    (m' : ((χ.pull pr).or (.at true)).mem g) :
    (sA hT hP tw s k).val g m rfl =
      (Part.of (P.res pr rfl (a₁ hP s k)) ((χ.pull pr).or (.at true))).val g m' rfl := by
  have e₀ : Γ.res g (Γ.res pr δ) = Γ.res (side (!e) (pr ∘ g)) γ := by
    rw [k]; simp only [Γ.res_res]; rfl
  have e₁ : P.res g rfl (P.res pr rfl (a₁ hP s k)) = P.res (side (!e) (pr ∘ g)) e₀ (aF hP s) := by
    refine (P.res_res pr g _ _ (Γ.res_res ..) _).trans ?_
    exact P.res_res (side (!e) id) (pr ∘ g) _ _ _ _
  refine Eq.trans ?_ e₁.symm
  rcases m' with m' | m'
  · have E := congrArg FibreEl.path (pt_left hT hP tw s (pr ∘ g)
      (z := zOf hP s k (pr ∘ g) m) (Γ.join (side (!e) id) (pr ∘ g) (congrArg _ k)) rfl m')
    refine (congrArg (P.res (gr g) (gr_ix g rfl)) E).trans ?_
    refine (P.res_res pr (gr g) _ _ (Γ.join pr (gr g) (gr_ix g rfl)) _).trans ?_
    exact P.res_res (side (!e) (pr ∘ g)) (pr ∘ gr g) _ _ _ _
  · have hg : gr g = side true id := funext fun l => congrArg (Prod.mk l) (m' l)
    have i : Γ.res g (Γ.res pr δ) = Γ.res id (Γ.res (pr ∘ g) δ) :=
      (Γ.res_res ..).trans (Γ.res_id _).symm
    have R := (pf hT hP tw s k (pr ∘ g) m).right
    refine (P.res_congr hg _ (hg ▸ gr_ix g rfl) _).trans ?_
    have R' := congrArg (P.res id i) R
    refine Eq.trans ?_ (R'.trans (P.res_res (side (!e) (pr ∘ g)) id _ _ _ _))
    exact (P.res_res (side true id) id _ _ _ _).symm

/-- The data of the correction. -/
noncomputable def sF : Part P (Γ.res pr δ) (((Φ.sieve δ).or χ).box true) :=
  ((sA hT hP tw s k).or (Part.of (P.res pr rfl (a₁ hP s k)) ((χ.pull pr).or (.at true)))
    (sF_agree hT hP tw s k)).mono _ fun _ m => by
      rcases m with (m | m) | m
      · exact .inl m
      · exact .inr (.inl m)
      · exact .inr (.inr m)

/-- The end after the correction. -/
noncomputable def b₁ : P.fam δ :=
  hP.comp (Γ.res pr δ) ((Φ.sieve δ).or χ) true (sF hT hP tw s k)
    ((Γ.res_id _).symm.trans (side_pr false id δ))

theorem b₁_mem (f : L → K) (m : Φ.mem (Γ.res f δ)) :
    P.res f rfl (b₁ hT hP tw s k) = w.map (pf hT hP tw s k f m).el := by
  have n : ((Φ.sieve δ).or χ).mem f := .inl m
  have i : Γ.res f δ = Γ.res (side false f) (Γ.res pr δ) := side_pr false f δ
  refine (hP.ext _ _ true (sF hT hP tw s k) _ f n rfl i).trans ?_
  have m' : ((Φ.sieve δ).pull pr).mem (side false f) := m
  refine (Part.or_left _ _ (sF_agree hT hP tw s k) (side false f) m' (.inl m') i).trans ?_
  exact (pf hT hP tw s k f m).left

theorem b₁_left (f : L → K) (m : χ.mem f) {ε : Γ.obj L} (l : ε = Γ.res f δ)
    (l' : ε = Γ.res (side (!e) f) γ) :
    P.res f l (b₁ hT hP tw s k) = P.res (side (!e) f) l' (aF hP s) := by
  have n : ((Φ.sieve δ).or χ).mem f := .inr m
  have i : ε = Γ.res (side false f) (Γ.res pr δ) := l.trans (side_pr false f δ)
  refine (hP.ext _ _ true (sF hT hP tw s k) _ f n l i).trans ?_
  have m' : ((χ.pull pr).or (.at true)).mem (side false f) := .inl m
  refine (Part.or_right _ _ (sF_agree hT hP tw s k) (side false f) m' (.inr m') i).trans ?_
  exact (P.res_res pr (side false f) _ _ l _).trans (P.res_res (side (!e) id) f _ _ _ _)

/-- **The composite in the glued type.** -/
noncomputable def compG : GlueEl w δ :=
  .mk w (b₁ hT hP tw s k) (fun f m => (pf hT hP tw s k f m).el)
    (fun f g h h' => congrArg FibreEl.el (pf_nat hT hP tw s k f g h h'))
    (fun f m => (b₁_mem hT hP tw s k f m).symm)

theorem compG_ext (f : L → K) (m : χ.mem f) {ε : Γ.obj L} (l : ε = Γ.res f δ)
    (n : ε = Γ.res (side (!e) f) γ) :
    (Glue w).res f l (compG hT hP tw s k) = s.val (side (!e) f) (.inl m) n := by
  refine GlueEl.ext ?_ fun g m' => ?_
  · refine (b₁_left hT hP tw s k f m l n).trans ?_
    have m' : (χ.box e).mem (side (!e) f) := .inl m
    exact hP.fill_ext _ _ _ _ _ m' _
  · have h : Φ.mem (Γ.res (f ∘ g) δ) := by rw [← Γ.res_res, ← l]; exact m'
    refine Eq.trans (congrArg (fun x => T.res id _ (FibreEl.el x))
      (pt_left hT hP tw s (f ∘ g) (z := zOf hP s k (f ∘ g) h) _ rfl (χ.comp g m))) ?_
    refine (GlueEl.res_at' _ id id (Γ.res_id _).symm _ ?_).trans ?_
    · exact (congrArg (Γ.res g) l).trans ((Γ.res_res ..).trans (Γ.res_id _).symm)
    · refine (at_val (s := s) (f := side (!e) (f ∘ g)) _ id _ g (side (!e) f) (Or.inl m) rfl n
        rfl).trans ?_
      exact GlueEl.at'_rfl _ _ _

end

/-! ### Naturality in the stage -/

section
variable (g : L → K) {γ' : Γ.obj (St.dbl L)} (l : γ' = Γ.res (up g) γ)

/-- The data at another stage. -/
abbrev sP : Part (Glue w) γ' ((χ.pull g).box e) := s.pull (up g) l _ fun _ h => h

theorem aF_base : P.res (up g) l (aF hP s) = aF hP (sP s g l) :=
  hP.fill_nat _ _ _ _ g l (fun _ => Iff.rfl) fun _ _ _ _ _ _ => rfl

include l in
theorem line_base {f : M → L} (hΦ : Φ.mem (Γ.res (up f) γ')) :
    Φ.mem (Γ.res (up (g ∘ f)) γ) := by rw [l, Γ.res_res] at hΦ; exact hΦ

include l in
theorem line_base_eq {f : M → L} (hΦ : Φ.mem (Γ.res (up f) γ')) :
    (⟨Γ.res (up f) γ', hΦ⟩ : Φ.psh.obj (St.dbl M)) =
      Φ.psh.res (up id) ⟨Γ.res (up (g ∘ f)) γ, line_base g l hΦ⟩ := by
  subst l; exact Subtype.ext ((Γ.res_res ..).trans (Γ.res_id _).symm)

theorem tF_base (f : M → L) (hΦ : Φ.mem (Γ.res (up f) γ')) :
    T.res (up id) (line_base_eq g l hΦ) (tF hT s (g ∘ f) (line_base g l hΦ)) =
      tF hT (sP s g l) f hΦ :=
  hT.fill_nat _ _ _ _ id _ (fun _ => Iff.rfl) fun _ _ _ _ _ _ => rfl

theorem tE_base (f : M → L) (hΦ : Φ.mem (Γ.res (up f) γ')) {z : Φ.psh.obj M} (h h') :
    tE hT (sP s g l) f hΦ (z := z) h = tE hT s (g ∘ f) (line_base g l hΦ) h' := by
  refine ((T.res_id _ (Φ.psh.res_id _).symm).symm.trans ?_).symm
  exact hT.nat' _ id (line_base_eq g l hΦ) _ _ (fun _ => Iff.rfl) fun _ _ _ _ _ _ => rfl

theorem om_base (f : M → L) (hΦ : Φ.mem (Γ.res (up f) γ')) {δ : Γ.obj (St.dbl M)} (h h') :
    om hT hP (sP s g l) f hΦ (δ := δ) h = om hT hP s (g ∘ f) (line_base g l hΦ) h' := by
  have q : Γ.res (mu f) γ' = Γ.res (up id) (Γ.res (mu (g ∘ f)) γ) := by
    rw [l]; simp only [Γ.res_res]; rfl
  refine ((P.res_id _ (Γ.res_id _).symm).symm.trans ?_).symm
  refine hP.nat' _ id q _ _ (fun _ => Iff.rfl) ?_
  intro N h i j η a b
  have b' : η = Γ.res (mu f ∘ h) γ' := Γ.join (mu f) h a
  have b'' : η = Γ.res (mu (g ∘ f) ∘ h) γ := Γ.join (mu (g ∘ f)) h b
  by_cases m : ((Sieve.at false).pull pr).mem h
  · have c : η = Γ.res (nu ∘ h) (Γ.res (up f) γ') := Γ.split (up f) (nu ∘ h) b'
    have c' : η = Γ.res (nu ∘ h) (Γ.res (up (g ∘ f)) γ) := Γ.split (up (g ∘ f)) (nu ∘ h) b''
    refine (sW_left hT hP (sP s g l) f hΦ h m _ _ c).trans
      (Eq.trans ?_ (sW_left hT hP s (g ∘ f) _ h m _ _ c').symm)
    rw [← tF_base hT s g l f hΦ]
    refine (congrArg (P.res (nu ∘ h) c) (w.nat (up id) (line_base_eq g l hΦ) _)).trans ?_
    exact P.res_res (up id) (nu ∘ h) _ _ _ _
  · have m₁ := (xi_mem i).resolve_left m
    refine (sW_right hT hP (sP s g l) f hΦ h m₁ _ _ b').trans
      (Eq.trans ?_ (sW_right hT hP s (g ∘ f) _ h m₁ _ _ b'').symm)
    rw [← aF_base hP s g l]
    exact P.res_res (up g) (mu f ∘ h) _ _ _ _

theorem pt_base (f : M → L) {z : (tot (P.sub Φ.incl)).obj M} (h h' k k') :
    pt hT hP tw (sP s g l) f (z := z) h h' = pt hT hP tw s (g ∘ f) k k' := by
  refine (((Fibre w).res_id _ ((tot (P.sub Φ.incl)).res_id _).symm).symm.trans ?_).symm
  refine tw.nat' _ id _ (fun g' => or_congr Iff.rfl ?_) fun g' i j η a b => ?_
  · rw [l, Γ.res_res]; rfl
  by_cases m : χ.mem (g ∘ f ∘ g')
  · exact (XP_left hT hP (sP s g l) f h h' g' m _ _).trans
      (XP_left hT hP s (g ∘ f) k k' g' m _ _).symm
  · have m₁ := i.resolve_left m
    have m₂ := j.resolve_left m
    refine (XP_right hT hP (sP s g l) f h h' g' m₁ _ _).trans
      (Eq.trans ?_ (XP_right hT hP s (g ∘ f) k k' g' m₂ _ _).symm)
    exact FibreEl.ext (tE_base hT s g l (f ∘ g') m₁ (z_res f h g' a) (z_res (g ∘ f) k (id ∘ g') b))
      (om_base hT hP s g l (f ∘ g') m₁ (pr_eq (f ∘ g') (z_res f h g' a))
        (pr_eq (g ∘ f ∘ g') (z_res (g ∘ f) k (id ∘ g') b)))

section
variable {δ : Γ.obj K} (k : δ = Γ.res (side (!e) id) γ) {ε : Γ.obj L} (m : ε = Γ.res g δ)
variable (n : ε = Γ.res (side (!e) id) γ')

theorem pf_base (f : M → L) (h : Φ.mem (Γ.res f ε)) (h' : Φ.mem (Γ.res (g ∘ f) δ))
    (c : zOf hP (sP s g l) n f h = (tot (P.sub Φ.incl)).res id (zOf hP s k (g ∘ f) h')) :
    (Fibre w).res id c (pf hT hP tw s k (g ∘ f) h') = pf hT hP tw (sP s g l) n f h := by
  have hz : (zOf hP (sP s g l) n f h).1.1 = Γ.res (side (!e) (g ∘ f)) γ :=
    z_res (g ∘ f) (Γ.join (side (!e) id) (g ∘ f) (congrArg _ k)) id c
  have hz' := z_res' hP s (g ∘ f) (Γ.join (side (!e) id) (g ∘ f) (congrArg _ k)) rfl id c hz
  exact (pt_nat hT hP tw s (g ∘ f) _ rfl id c hz hz').trans
    (pt_base hT hP tw s g l f _ rfl hz hz').symm

include m

theorem zOf_base (f : M → L) (h : Φ.mem (Γ.res f ε)) (h' : Φ.mem (Γ.res (g ∘ f) δ)) :
    zOf hP (sP s g l) n f h = (tot (P.sub Φ.incl)).res id (zOf hP s k (g ∘ f) h') := by
  refine tot_mk (Subtype.ext ((congrArg (Γ.res f) m).trans
    ((Γ.res_res ..).trans (Γ.res_id _).symm))) ?_
  change P.res (side (!e) f) _ (aF hP (sP s g l)) = P.res id _ (P.res (side (!e) (g ∘ f)) _ _)
  rw [← aF_base hP s g l]
  refine (P.res_res (up g) (side (!e) f) _ _ ?_ _).trans
    (P.res_res (side (!e) (g ∘ f)) id _ _ ?_ _).symm
  all_goals
    change Γ.res f ε = Γ.res (side (!e) (g ∘ f)) γ
    rw [m, k]; simp only [Γ.res_res]; rfl

theorem mem_base (f : M → L) : Φ.mem (Γ.res f ε) ↔ Φ.mem (Γ.res (g ∘ f) δ) := by
  rw [m, Γ.res_res]

theorem b₁_base : P.res g m (b₁ hT hP tw s k) = b₁ hT hP tw (sP s g l) n := by
  have q : Γ.res pr ε = Γ.res (up g) (Γ.res pr δ) := by
    rw [m]; simp only [Γ.res_res]; rfl
  refine hP.nat' _ g q _ _ (fun f => or_congr (mem_base g m f) Iff.rfl) ?_
  intro N h i j η a b
  have a' : η = Γ.res (pr ∘ h) ε := Γ.join pr h a
  by_cases i' : ((Φ.sieve ε).pull pr).mem h
  · have j' : ((Φ.sieve δ).pull pr).mem (up g ∘ h) := (mem_base g m (pr ∘ h)).1 i'
    refine (Part.or_left _ _ (sF_agree hT hP tw (sP s g l) n) h i' (.inl i') a).trans
      (Eq.trans ?_ (Part.or_left _ _ (sF_agree hT hP tw s k) (up g ∘ h) j' (.inl j') b).symm)
    have E := congrArg FibreEl.path (pf_base hT hP tw s g l k n (pr ∘ h) i' j'
      (zOf_base hP s g l k m n (pr ∘ h) i' j'))
    refine (congrArg (P.res (gr h) (gr_ix h a)) E).symm.trans ?_
    exact P.res_res (up id) (gr h) _ _ _ _
  · have i₁ : ((χ.pull g |>.pull pr).or (.at true)).mem h := by
      rcases i with (i | i) | i
      · exact absurd i i'
      · exact .inl i
      · exact .inr i
    have j₁ : ((χ.pull pr).or (.at true)).mem (up g ∘ h) := i₁
    refine (Part.or_right _ _ (sF_agree hT hP tw (sP s g l) n) h i₁ (.inr i₁) a).trans
      (Eq.trans ?_ (Part.or_right _ _ (sF_agree hT hP tw s k) (up g ∘ h) j₁ (.inr j₁) b).symm)
    have c : η = Γ.res (side (!e) (g ∘ pr ∘ h)) γ := by
      rw [a', m, k]; simp only [Γ.res_res]; rfl
    refine (P.res_res pr h _ _ a' _).trans ((P.res_res (side (!e) id) (pr ∘ h) _ _
      (Γ.split (up g) (side (!e) (pr ∘ h)) c |>.trans (by rw [l]; rfl)) _).trans (Eq.trans ?_
        ((P.res_res pr (up g ∘ h) _ _ (Γ.join pr (up g ∘ h) b) _).trans
          (P.res_res (side (!e) id) (g ∘ pr ∘ h) _ _ c _)).symm))
    rw [← aF_base hP s g l]
    exact P.res_res (up g) (side (!e) (pr ∘ h)) _ _ _ _

theorem compG_nat : (Glue w).res g m (compG hT hP tw s k) = compG hT hP tw (sP s g l) n := by
  refine GlueEl.ext (b₁_base hT hP tw s g l k m n) fun f h => ?_
  have h' := (mem_base g m f).1 h
  exact congrArg FibreEl.el (pf_base hT hP tw s g l k n f h h' (zOf_base hP s g l k m n f h h'))

end
end
end GlueFib

/-- **The glued type has composition**, if `w` is an equivalence. -/
noncomputable def Fib.glue (hT : Fib T) (hP : Fib P) (tw : Triv (Fibre w)) : Fib (Glue w) where
  comp := fun _ _ _ s _ k => GlueFib.compG hT hP tw s k
  ext := fun _ _ _ s _ k _ f m _ l n => GlueFib.compG_ext hT hP tw s k f m l n
  nat := fun _ _ _ s _ k _ g _ l _ m n => GlueFib.compG_nat hT hP tw s g l k m n

end ComputationalPaths.DependentPath.Corner
