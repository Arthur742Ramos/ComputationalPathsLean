import ComputationalPaths.Path.Rewrite.RwEq

/-!
# The primitive trace-collapse derivation

Dependency-light extraction of the existing construction from
`TypeTheory.QuotientPathInduction`. The public namespace and declarations
are preserved. No quotient or additional rewrite rule is introduced.

The last section shows that the primitive steps do not terminate on raw paths.
-/

namespace ComputationalPaths.Path.QuotientPathInduction

universe u

/-- An ambient equality recorded with no rewrite steps. -/
noncomputable def emptyTrace {A : Type u} {a b : A} (h : a = b) : Path a b :=
  Path.mk [] h

@[simp] theorem emptyTrace_steps {A : Type u} {a b : A} (h : a = b) :
    (emptyTrace h).steps = [] := rfl

theorem emptyTrace_eq {A : Type u} {a b : A} (h h' : a = b) :
    emptyTrace h = emptyTrace h' := rfl

@[simp] theorem emptyTrace_refl {A : Type u} (a : A) :
    emptyTrace (rfl : a = a) = Path.refl a := rfl

@[simp] theorem lamCongr_steps {A : Type u} {α : Type u} {f g : α → A}
    (p : ∀ x : α, Path (f x) (g x)) :
    (Path.lamCongr (f := f) (g := g) p).steps = [] := rfl

/-- The existing application-beta rule relates the empty trace to any
path, because lambda congruence records an empty trace. -/
noncomputable def stepEmptyTrace {A : Type u} {a b : A} (p : Path a b) :
    Step (emptyTrace p.proof) p :=
  Step.fun_app_beta (A := A) (α := PUnit.{u + 1})
    (f := fun _ => a) (g := fun _ => b) (fun _ => p) PUnit.unit

noncomputable def rweqEmptyTrace {A : Type u} {a b : A} (p : Path a b) :
    RwEq (emptyTrace p.proof) p := rweq_of_step (stepEmptyTrace p)

/-- The same explicit two-stage derivation used by quotient path induction.
The intermediate path is trace-free; the endpoints retain their raw traces. -/
noncomputable def rweqAny {A : Type u} {a b : A} (p q : Path a b) : RwEq p q :=
  rweq_trans (rweq_symm (rweqEmptyTrace p)) (rweqEmptyTrace q)

theorem rweq_total {A : Type u} {a b : A} (p q : Path a b) :
    Nonempty (RwEq p q) := ⟨rweqAny p q⟩

/-! ## Multi-step rewriting is total as well

`Rw` is not symmetric by definition, but it still relates every two parallel raw
paths, in both directions.  Confluence and local confluence of `Rw` on raw paths
follow at once and say nothing about the rules. -/

/-- One step inserts any loop at the start of a path. -/
noncomputable def stepInsertLeft {A : Type u} {a b : A} (l : Path a a) (q : Path a b) :
    Step q (Path.trans l q) := by
  have s := Step.trans_congr_left q (stepEmptyTrace l)
  have h : Path.trans (emptyTrace l.proof) q = q := by
    cases q
    rfl
  rw [h] at s
  exact s

/-- Any raw path rewrites to any parallel one: insert `q · p⁻¹` and cancel. -/
theorem rw_any {A : Type u} {a b : A} (p q : Path a b) : Rw p q := by
  have s₁ : Step p (Path.trans (Path.trans q (Path.symm p)) p) :=
    stepInsertLeft (Path.trans q (Path.symm p)) p
  have s₂ : Step (Path.trans (Path.trans q (Path.symm p)) p)
      (Path.trans q (Path.trans (Path.symm p) p)) := Step.trans_assoc q (Path.symm p) p
  have s₃ : Step (Path.trans q (Path.trans (Path.symm p) p))
      (Path.trans q (Path.refl b)) := Step.trans_congr_right q (Step.symm_trans p)
  have s₄ : Step (Path.trans q (Path.refl b)) q := Step.trans_refl_right q
  exact (((Rw.refl p).tail s₁).tail s₂).tail s₃ |>.tail s₄

/-! ## Primitive steps do not terminate on raw paths

`Path.trans (Path.refl a) p` computes to `p`, so Rule 3 (`trans_refl_left`)
relates every raw path to itself.  Termination and normal forms therefore need
abstract expressions, where `trans refl p` and `p` are different terms.  They are
proved there for the groupoid fragment: see `GroupoidTRS.Expr.termination` and
`GroupoidConfluence.cstep_termination`. -/

/-- Every raw path has a primitive step to itself. -/
noncomputable def stepSelf {A : Type u} {a b : A} (p : Path a b) : Step p p :=
  Step.trans_refl_left p

/-- No raw path is a normal form for `Step`. -/
theorem no_step_normal_form {A : Type u} {a b : A} (p : Path a b) :
    ∃ q : Path a b, Nonempty (Step p q) :=
  ⟨p, ⟨stepSelf p⟩⟩

/-- `Step` is not terminating on the paths from `a` to `b`, as soon as there is
one such path. -/
theorem step_not_wellFounded {A : Type u} {a b : A} (p : Path a b) :
    ¬ WellFounded (fun y x : Path a b => Nonempty (Step x y)) := by
  intro wf
  induction wf.apply p with
  | intro x _ ih => exact ih x ⟨stepSelf x⟩

end ComputationalPaths.Path.QuotientPathInduction
