/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.HoTT.PushoutPaths
import ComputationalPaths.Path.Logic.HomotopyTypeTheory

/-!
# Higher inductive types as quotients

Facts about the circle, interval, suspension, propositional truncation, set truncation,
pushouts and quotients, all built with `Quot`.  These types have no higher paths, so several
statements compare two proofs of the same equality or count the steps of a trace.  The
propositional truncation has at most one element (`proptrunc_isProp`).  Every type is a set,
so the set truncation `STrunc A` is a copy of `A` (`strunc_mk_bijective`); it has the
universal property of the set truncation (`strunc_setTruncation`).
-/

namespace ComputationalPaths
namespace Path
namespace HoTT
namespace HITDeep

open ComputationalPaths.Path
open ComputationalPaths.Path.HoTT.Pushouts

universe u v w

/-! ## Interval type -/

/-- The interval I has two endpoints and a path between them. -/
inductive IntervalRel : Bool → Bool → Prop where
  | seg : IntervalRel false true

/-- The interval type. -/
noncomputable def Interval : Type := Quot IntervalRel

/-- The left end of the interval. -/
noncomputable def Interval.zero : Interval := Quot.mk _ false
/-- The right end of the interval. -/
noncomputable def Interval.one  : Interval := Quot.mk _ true

theorem Interval.seg_eq : Interval.zero = Interval.one :=
  Quot.sound IntervalRel.seg

/-- The path from the left end to the right end. -/
noncomputable def Interval.segPath : Path Interval.zero Interval.one :=
  Path.mk [Step.mk _ _ Interval.seg_eq] Interval.seg_eq

/-- Interval elimination. -/
noncomputable def Interval.lift {D : Type v} (d₀ d₁ : D) (h : d₀ = d₁) : Interval → D :=
  Quot.lift (fun b => if b then d₁ else d₀) (fun a b r => by cases r; exact h)

/-- The interval segment composed with its inverse is trivial. -/
theorem interval_seg_trans_symm :
    (Path.trans Interval.segPath (Path.symm Interval.segPath)).toEq = rfl := by
  simp

/-- The interval segment has exactly one step. -/
theorem interval_seg_steps_length :
    Interval.segPath.steps.length = 1 := by
  simp [Interval.segPath]

/-- Double reversal of interval segment recovers the original proof. -/
theorem interval_seg_symm_symm :
    Path.symm (Path.symm Interval.segPath) = Interval.segPath := by
  simp [Interval.segPath, Path.symm]

/-! ## Deep circle properties -/

/-- Circle loop iterated twice via trans. -/
noncomputable def Circle.loop2 : Path Circle.base Circle.base :=
  Path.trans Circle.loop Circle.loop

/-- The loop of the circle, three times. -/
noncomputable def Circle.loop3 : Path Circle.base Circle.base :=
  Path.trans Circle.loop2 Circle.loop

/-- Triple loop associativity: (loop ∘ loop) ∘ loop = loop ∘ (loop ∘ loop). -/
theorem circle_loop3_assoc :
    Path.trans (Path.trans Circle.loop Circle.loop) Circle.loop =
    Path.trans Circle.loop (Path.trans Circle.loop Circle.loop) := by
  exact Path.trans_assoc Circle.loop Circle.loop Circle.loop

/-- The inverse of loop2 decomposes as trans of inverses. -/
theorem circle_loop2_symm :
    Path.symm Circle.loop2 =
    Path.trans (Path.symm Circle.loop) (Path.symm Circle.loop) := by
  exact Path.symm_trans Circle.loop Circle.loop

/-- Loop composed with its inverse is toEq-trivial. -/
theorem circle_loop_cancel :
    (Path.trans Circle.loop (Path.symm Circle.loop)).toEq = rfl := by
  simp

/-- Steps of loop2 are the concatenation of loop's steps with itself. -/
theorem circle_loop2_steps :
    Circle.loop2.steps = Circle.loop.steps ++ Circle.loop.steps := rfl

/-- Inverse of circle loop has same number of steps. -/
theorem circle_loop_symm_steps_length :
    (Path.symm Circle.loop).steps.length = Circle.loop.steps.length := by
  simp [Path.symm]

/-! ## Suspension functor -/

/-- Map on suspensions induced by a function. -/
noncomputable def Susp.map {A B : Type u} (f : A → B) : Susp A → Susp B :=
  Pushout.lift (fun _ => @Susp.north B) (fun _ => @Susp.south B)
    (fun a => by
      show @Susp.north B = @Susp.south B
      exact (Susp.merid (f a)).proof)

/-- Suspension map sends north to north. -/
theorem Susp.map_north {A B : Type u} (f : A → B) :
    Susp.map f (@Susp.north A) = @Susp.north B := rfl

/-- Suspension map sends south to south. -/
theorem Susp.map_south {A B : Type u} (f : A → B) :
    Susp.map f (@Susp.south A) = @Susp.south B := rfl

/-- Identity suspension map acts as identity on north. -/
theorem Susp.map_id_north {A : Type u} :
    Susp.map (id : A → A) (@Susp.north A) = @Susp.north A := rfl

/-- Composition of suspension maps on north. -/
theorem Susp.map_comp_north {A B C : Type u} (f : A → B) (g : B → C) :
    Susp.map g (Susp.map f (@Susp.north A)) = Susp.map (g ∘ f) (@Susp.north A) := rfl

/-- Composition of suspension maps on south. -/
theorem Susp.map_comp_south {A B C : Type u} (f : A → B) (g : B → C) :
    Susp.map g (Susp.map f (@Susp.south A)) = Susp.map (g ∘ f) (@Susp.south A) := rfl

/-! ## Pushout deep properties -/

/-- GluePath has exactly one step. -/
theorem pushout_gluePath_one_step {A B C : Type u} {s : Span A B C} (c : C) :
    (Pushout.gluePath (s := s) c).steps.length = 1 := by
  simp [Pushout.gluePath]

/-- GluePath under congrArg through lift. -/
theorem pushout_lift_glue_path {A B C : Type u} {s : Span A B C} {D : Type v}
    (fA : A → D) (fB : B → D)
    (hglue : ∀ c, fA (s.left c) = fB (s.right c))
    (c : C) :
    _root_.congrArg (Pushout.lift fA fB hglue) (Pushout.glue c) = hglue c :=
  Subsingleton.elim _ _

/-- Pushout map identity: inl ∘ id lands on inl. -/
theorem pushout_map_id_inl {A B C : Type u} {s : Span A B C} (a : A) :
    Pushout.map (s₁ := s) (s₂ := s) id id id
      (fun _ => rfl) (fun _ => rfl) (Pushout.inl a) = Pushout.inl a := rfl

/-- Pushout map identity: inr ∘ id lands on inr. -/
theorem pushout_map_id_inr {A B C : Type u} {s : Span A B C} (b : B) :
    Pushout.map (s₁ := s) (s₂ := s) id id id
      (fun _ => rfl) (fun _ => rfl) (Pushout.inr b) = Pushout.inr b := rfl

/-! ## Quotient as HIT -/

/-- A setoid quotient as a HIT via Quot. -/
noncomputable def HITQuot {A : Type u} (R : A → A → Prop) : Type u := Quot R

/-- The class of an element. -/
noncomputable def HITQuot.cls {A : Type u} {R : A → A → Prop} (a : A) : HITQuot R := Quot.mk R a

/-- The path between the classes of two related elements. -/
noncomputable def HITQuot.clsPath {A : Type u} {R : A → A → Prop} {a b : A} (r : R a b) :
    Path (HITQuot.cls a : HITQuot R) (HITQuot.cls b) :=
  Path.mk [Step.mk _ _ (Quot.sound r)] (Quot.sound r)

/-- Quotient class path composed with inverse is trivial. -/
theorem hitquot_cls_cancel {A : Type u} {R : A → A → Prop} {a b : A} (r : R a b) :
    (Path.trans (HITQuot.clsPath r) (Path.symm (HITQuot.clsPath r))).toEq = rfl := by
  simp

/-- Quotient class path has one step. -/
theorem hitquot_cls_steps {A : Type u} {R : A → A → Prop} {a b : A} (r : R a b) :
    (HITQuot.clsPath r).steps.length = 1 := by
  simp [HITQuot.clsPath]

/-- Quotient elimination. -/
noncomputable def HITQuot.lift {A : Type u} {R : A → A → Prop} {D : Type v}
    (f : A → D) (h : ∀ a b, R a b → f a = f b) : HITQuot R → D :=
  Quot.lift f (fun a b r => h a b r)

/-- Quotient lift computes on cls. -/
theorem hitquot_lift_cls {A : Type u} {R : A → A → Prop} {D : Type v}
    (f : A → D) (h : ∀ a b, R a b → f a = f b) (a : A) :
    HITQuot.lift f h (HITQuot.cls a) = f a := rfl

/-! ## Propositional truncation as HIT -/

/-- Truncation relation: all elements are identified. -/
inductive TruncRel (A : Type u) : A → A → Prop where
  | trunc (a b : A) : TruncRel A a b

/-- Propositional truncation ‖A‖. -/
noncomputable def PropTrunc (A : Type u) : Type u := Quot (TruncRel A)

/-- The image of an element in the propositional truncation. -/
noncomputable def PropTrunc.mk {A : Type u} (a : A) : PropTrunc A := Quot.mk _ a

/-- The truncation path: all elements are identified. -/
noncomputable def PropTrunc.truncPath {A : Type u} (a b : A) :
    Path (PropTrunc.mk a : PropTrunc A) (PropTrunc.mk b) :=
  Path.mk [Step.mk _ _ (Quot.sound (TruncRel.trunc a b))] (Quot.sound (TruncRel.trunc a b))

/-- The propositional truncation is a proposition: any two elements are equal. -/
theorem proptrunc_isProp {A : Type u} (x y : PropTrunc A) : x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact (PropTrunc.truncPath a b).proof

/-- The truncation path chain proof: mk a → mk b → mk c. -/
theorem proptrunc_trans_chain_proof {A : Type u} (a b c : A) :
    (Path.trans (PropTrunc.truncPath a b) (PropTrunc.truncPath b c)).proof =
    (PropTrunc.truncPath a c).proof :=
  Subsingleton.elim _ _

/-- PropTrunc elimination into propositions. -/
noncomputable def PropTrunc.lift {A : Type u} {B : Type v}
    (f : A → B) (hprop : ∀ x y : B, x = y) : PropTrunc A → B :=
  Quot.lift f (fun a b _ => hprop (f a) (f b))

/-- PropTrunc lift computes on mk. -/
theorem proptrunc_lift_mk {A : Type u} {B : Type v}
    (f : A → B) (hprop : ∀ x y : B, x = y) (a : A) :
    PropTrunc.lift f hprop (PropTrunc.mk a) = f a := rfl

/-! ## The set truncation -/

variable {A : Type u}

/-- The relation that identifies points joined by a path. -/
inductive STruncRel (A : Type u) : A → A → Prop where
  | identify {a b : A} (p : Path a b) : STruncRel A a b

/-- The set truncation `‖A‖₀`: the quotient of `A` that identifies points joined by a path.  A
path carries an equality between its ends, so nothing new is identified, and `STrunc A` is a copy
of `A` (`strunc_mk_bijective`).  In HoTT this holds exactly for sets, and here every type is one. -/
def STrunc (A : Type u) : Type u := Quot (STruncRel A)

/-- The class of a point. -/
def STrunc.mk (a : A) : STrunc A := Quot.mk _ a

/-- Points joined by a path have the same class.  The trace is one step, whatever the trace of
`p` is. -/
noncomputable def STrunc.path {a b : A} (p : Path a b) : Path (STrunc.mk a) (STrunc.mk b) :=
  Path.mk [Step.mk _ _ (Quot.sound (STruncRel.identify p))]
    (Quot.sound (STruncRel.identify p))

/-- Elimination: a map that has a path between its values at joined points factors through the
truncation.  Every map has one, by `Path.congrArg`.  In HoTT the target `C` has to be a set, and
here every type is one, so `C` is arbitrary. -/
def STrunc.lift {C : Type v} (f : A → C) (h : ∀ a b : A, Path a b → Path (f a) (f b)) :
    STrunc A → C :=
  Quot.lift f fun a b ⟨p⟩ => (h a b p).proof

/-- `STrunc.lift` computes on classes. -/
theorem strunc_lift_mk {C : Type v} (f : A → C) (h : ∀ a b : A, Path a b → Path (f a) (f b))
    (a : A) : STrunc.lift f h (STrunc.mk a) = f a := rfl

/-- `STrunc.lift f` is the only map with the values of `f` on classes. -/
theorem strunc_lift_unique {C : Type v} (f : A → C)
    (h : ∀ a b : A, Path a b → Path (f a) (f b)) (g : STrunc A → C)
    (hg : ∀ a, g (STrunc.mk a) = f a) : g = STrunc.lift f h := by
  funext x
  obtain ⟨a⟩ := x
  exact hg a

/-- Two points have the same class exactly if a path joins them. -/
theorem strunc_mk_eq_iff (a b : A) : STrunc.mk a = STrunc.mk b ↔ Nonempty (Path a b) := by
  refine ⟨fun h => ⟨Path.stepChain ?_⟩, fun ⟨p⟩ => (STrunc.path p).proof⟩
  exact _root_.congrArg (STrunc.lift (fun x : A => x) fun _ _ p => p) h

/-- `STrunc A` is a copy of `A`. -/
theorem strunc_mk_bijective :
    (∀ a b : A, STrunc.mk a = STrunc.mk b → a = b) ∧ ∀ x : STrunc A, ∃ a, STrunc.mk a = x := by
  refine ⟨fun a b h => ?_, by rintro ⟨a⟩; exact ⟨a, rfl⟩⟩
  obtain ⟨p⟩ := (strunc_mk_eq_iff a b).1 h
  exact p.proof

/-- `STrunc A` has the universal property of the set truncation. -/
noncomputable def strunc_setTruncation (A : Type u) :
    ComputationalPaths.Path.Logic.HomotopyTypeTheory.SetTruncation A where
  carrier := STrunc A
  incl := STrunc.mk
  path_irrel := fun _ _ _ _ => rfl
  factor := fun _ f => STrunc.lift f fun _ _ p => Path.congrArg f p
  factor_comm := fun _ _ _ => rfl
  factor_unique := fun _ f g hg => strunc_lift_unique f _ g hg

/-- The set truncation of `Bool` has two elements.  Its propositional truncation has one, by
`proptrunc_isProp`. -/
theorem strunc_bool_ne : STrunc.mk true ≠ STrunc.mk false :=
  fun h => Bool.noConfusion (strunc_mk_bijective.1 _ _ h)

/-- The map to the propositional truncation, which identifies any two points. -/
noncomputable def STrunc.toPropTrunc : STrunc A → PropTrunc A :=
  STrunc.lift PropTrunc.mk fun a b _ => PropTrunc.truncPath a b

/-- For `Bool` the map to the propositional truncation isn't injective. -/
theorem strunc_toPropTrunc_not_injective :
    ¬ ∀ x y : STrunc Bool, STrunc.toPropTrunc x = STrunc.toPropTrunc y → x = y :=
  fun h => strunc_bool_ne (h _ _ (proptrunc_isProp _ _))

/-! ## Deep multi-step chains -/

/-- Four-fold loop on circle with full reassociation. -/
theorem circle_loop4_reassoc :
    Path.trans (Path.trans (Path.trans Circle.loop Circle.loop) Circle.loop) Circle.loop =
    Path.trans Circle.loop (Path.trans Circle.loop (Path.trans Circle.loop Circle.loop)) :=
  Path.trans_assoc_fourfold Circle.loop Circle.loop Circle.loop Circle.loop

/-- The symm of a trans-chain decomposes — using loop. -/
theorem pushout_symm_loop {A B C : Type u} {s : Span A B C}
    (c : C) :
    let p := Pushout.gluePath (s := s) c
    Path.symm (Path.trans p (Path.symm p)) =
    Path.trans (Path.symm (Path.symm p)) (Path.symm p) := by
  exact Path.symm_trans _ _

/-- Meridian path trans then symm chain in suspension. -/
theorem susp_merid_chain {A : Type u} (a₁ a₂ a₃ : A) :
    Path.trans (Susp.loop a₁ a₂) (Susp.loop a₂ a₃) =
    Path.trans
      (Path.trans (Susp.merid a₁) (Path.symm (Susp.merid a₂)))
      (Path.trans (Susp.merid a₂) (Path.symm (Susp.merid a₃))) := rfl

/-- Suspension double loop is associative inner expansion. -/
theorem susp_double_loop_assoc {A : Type u} (a₁ a₂ a₃ : A) :
    Path.trans (Susp.loop a₁ a₂) (Susp.loop a₂ a₃) =
    Path.trans (Path.trans (Susp.merid a₁) (Path.symm (Susp.merid a₂)))
               (Path.trans (Susp.merid a₂) (Path.symm (Susp.merid a₃))) := by
  rfl

/-- Fourfold meridian chain reassociation. -/
theorem susp_merid_fourfold {A : Type u} (a : A) :
    Path.trans
      (Path.trans (Path.trans (Susp.merid a) (Path.symm (Susp.merid a)))
                  (Susp.merid a))
      (Path.symm (Susp.merid a)) =
    Path.trans (Susp.merid a)
      (Path.trans (Path.symm (Susp.merid a))
        (Path.trans (Susp.merid a) (Path.symm (Susp.merid a)))) := by
  exact Path.trans_assoc_fourfold (Susp.merid a) (Path.symm (Susp.merid a))
    (Susp.merid a) (Path.symm (Susp.merid a))

/-- CongrArg through quotient cls preserves path structure. -/
theorem congrArg_hitquot_cls {A : Type u} {R : A → A → Prop}
    {a₁ a₂ : A} (p : Path a₁ a₂) :
    (congrArg (HITQuot.cls (R := R)) p).steps =
      p.steps.map (Step.map (HITQuot.cls (R := R))) := rfl

/-- Interval path under congrArg. -/
theorem interval_congrArg {D : Type v} (f : Interval → D) :
    (congrArg f Interval.segPath).proof =
      _root_.congrArg f Interval.seg_eq := rfl

/-- Wedge glue path symm-symm roundtrip. -/
theorem wedge_glue_symm_symm {A B : Type u} {a₀ : A} {b₀ : B} :
    Path.symm (Path.symm (@Wedge.gluePath A B a₀ b₀)) = @Wedge.gluePath A B a₀ b₀ := by
  simp [Wedge.gluePath, Path.symm]

/-- Coequalizer paths have one step each. -/
theorem coeq_path_one_step {X Y : Type u} {f g : X → Y} (x : X) :
    (Coequalizer.coeqPath (f := f) (g := g) x).steps.length = 1 := by
  simp [Coequalizer.coeqPath]

/-- Steps length of suspension loop. -/
theorem susp_loop_steps_length {A : Type u} (a₁ a₂ : A) :
    (Susp.loop a₁ a₂).steps.length = 2 := by
  simp [Susp.loop, Susp.merid, Pushout.gluePath, Path.trans, Path.symm]
  rfl

end HITDeep
end HoTT
end Path
end ComputationalPaths
