/-
# Post-composition with a loop

Several geometric modules use the relation "`q` is `p` followed by some loop at the
endpoint" as their rewrite relation on paths, compared by equality of traces.  This
module decides when that relation is confluent.

* If the two loops only have steps at the endpoint, they can be joined
  (`postCompose_join`).
* A trace may also contain steps at other elements.  Then the relation is confluent
  exactly when the carrier has at most one element (`postCompose_confluent_iff`): two
  different elements give two loops whose traces start differently, and nothing
  appended later makes them agree.
-/

import ComputationalPaths.Path.Basic.Core

/-!
# Confluence of post-composition with a loop

`PostComposes p q` says that `q` is `p` followed by a loop at the endpoint, with paths
compared including their traces.

* `postCompose_join`: two extensions by loops whose steps all start at the endpoint can be
  joined.
* `postCompose_confluentAt_iff`, `postCompose_confluent_iff`: the relation is confluent
  exactly when the carrier has at most one element.
-/

namespace ComputationalPaths
namespace Path

universe u

variable {A : Type u}

/-- The path `q` is `p` followed by a loop at the endpoint. -/
def PostComposes {x y : A} (p q : Path x y) : Prop :=
  ∃ r : Path y y, q = Path.trans p r

/-- Confluence of `PostComposes` for paths from `x` to `y`, with equality of paths,
traces included. -/
def PostComposeConfluentAt (x y : A) : Prop :=
  ∀ p q₁ q₂ : Path x y, PostComposes p q₁ → PostComposes p q₂ →
    ∃ q₃ : Path x y, PostComposes q₁ q₃ ∧ PostComposes q₂ q₃

/-- A trace with all its steps at `y` is determined by its length. -/
theorem steps_eq_replicate {y : A} :
    ∀ {l : List (Step A)}, (∀ s ∈ l, s.src = y) →
      l = List.replicate l.length (Step.mk y y rfl)
  | [], _ => rfl
  | ⟨a, b, hab⟩ :: l, h => by
      have ha : a = y := h _ (List.mem_cons_self ..)
      subst ha hab
      rw [List.length_cons, List.replicate_succ,
        ← steps_eq_replicate fun s hs => h s (List.mem_cons_of_mem _ hs)]

/-- Two extensions of `p` by loops with all their steps at the endpoint can be joined. -/
theorem postCompose_join {x y : A} (p : Path x y) (r₁ r₂ : Path y y)
    (h₁ : ∀ s ∈ r₁.steps, s.src = y) (h₂ : ∀ s ∈ r₂.steps, s.src = y) :
    ∃ q : Path x y, PostComposes (Path.trans p r₁) q ∧ PostComposes (Path.trans p r₂) q := by
  refine ⟨Path.trans (Path.trans p r₁) r₂, ⟨r₂, rfl⟩, ⟨r₁, ?_⟩⟩
  have hc : r₁.steps ++ r₂.steps = r₂.steps ++ r₁.steps := by
    rw [steps_eq_replicate h₁, steps_eq_replicate h₂, List.replicate_append_replicate,
      List.replicate_append_replicate, Nat.add_comm]
  simp only [Path.trans, List.append_assoc, hc]

/-- For loops at any element, post-composition is confluent exactly when the carrier
has at most one element. -/
theorem postCompose_confluentAt_iff (x : A) :
    PostComposeConfluentAt x x ↔ Subsingleton A := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨q, ⟨r₁, h₁⟩, ⟨r₂, h₂⟩⟩ :=
      h (Path.refl x) (Path.mk [Step.mk a a rfl] rfl) (Path.mk [Step.mk b b rfl] rfl)
        ⟨Path.mk [Step.mk a a rfl] rfl, rfl⟩ ⟨Path.mk [Step.mk b b rfl] rfl, rfl⟩
    have hs := _root_.congrArg Path.steps (h₁.symm.trans h₂)
    simp only [Path.trans, List.cons_append, List.nil_append, List.cons.injEq] at hs
    exact _root_.congrArg Step.src hs.1
  · rintro hA p _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
    exact postCompose_join p r₁ r₂ (fun _ _ => Subsingleton.elim _ _)
      (fun _ _ => Subsingleton.elim _ _)

/-- Post-composition is confluent for all endpoints exactly when the carrier has at most
one element. -/
theorem postCompose_confluent_iff :
    (∀ x y : A, PostComposeConfluentAt x y) ↔ Subsingleton A := by
  constructor
  · exact fun h => ⟨fun a b => ((postCompose_confluentAt_iff a).mp (h a a)).elim a b⟩
  · intro hA x y
    obtain rfl := hA.elim x y
    exact (postCompose_confluentAt_iff x).mpr hA

end Path
end ComputationalPaths
