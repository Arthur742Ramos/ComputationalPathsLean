/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Algebraic effects: the free monad and its handlers

A computation is a tree (`FreeEff`): either a value, or an operation with a
parameter and a continuation that receives the answer of the operation.
Operations, parameters and answers are natural numbers.

The file proves the monad and functor laws for every computation, defines the
action of a handler on a computation as a fold (`Handler.run`), and shows that
running `bind m f` is running `m` with the return clause `fun a => h.run (f a)`.
Two handlers are given: state, with the four equations of `get` and `put`, and
exceptions, under which nothing after a raise is run.

## References

- Plotkin & Power, "Algebraic Operations and Generic Effects"
- Plotkin & Pretnar, "Handlers of Algebraic Effects"
-/

namespace ComputationalPaths
namespace Path
namespace Computation
namespace EffectPaths

universe u v

open ComputationalPaths.Path

/-! ## The free monad -/

/-- Computations: a value, or the operation with a given number and parameter,
followed by a continuation that receives its answer. -/
inductive FreeEff (α : Type u) where
  | pure : α → FreeEff α
  | op : Nat → Nat → (Nat → FreeEff α) → FreeEff α

namespace FreeEff

variable {α β γ : Type u}

/-- Map a function over the values of a computation. -/
noncomputable def map (f : α → β) : FreeEff α → FreeEff β
  | pure a => pure (f a)
  | op i p k => op i p (fun r => map f (k r))

/-- Continue a computation with `f`. -/
noncomputable def bind (m : FreeEff α) (f : α → FreeEff β) : FreeEff β :=
  match m with
  | pure a => f a
  | op i p k => op i p (fun r => bind (k r) f)

/-- `pure` is a left unit of `bind`. -/
noncomputable def bind_pure_left (a : α) (f : α → FreeEff β) :
    Path (bind (pure a) f) (f a) :=
  Path.refl (f a)

/-- `pure` is a right unit of `bind`. -/
noncomputable def bind_pure_right (m : FreeEff α) : Path (bind m pure) m :=
  Path.stepChain (by
    induction m with
    | pure a => rfl
    | op i p k ih => exact _root_.congrArg (op i p) (funext ih))

/-- `bind` is associative. -/
noncomputable def bind_assoc (m : FreeEff α) (f : α → FreeEff β) (g : β → FreeEff γ) :
    Path (bind (bind m f) g) (bind m (fun a => bind (f a) g)) :=
  Path.stepChain (by
    induction m with
    | pure a => rfl
    | op i p k ih => exact _root_.congrArg (op i p) (funext ih))

/-- `map` preserves identities. -/
noncomputable def map_id (m : FreeEff α) : Path (map id m) m :=
  Path.stepChain (by
    induction m with
    | pure a => rfl
    | op i p k ih => exact _root_.congrArg (op i p) (funext ih))

/-- `map` preserves composition. -/
noncomputable def map_comp (f : α → β) (g : β → γ) (m : FreeEff α) :
    Path (map g (map f m)) (map (g ∘ f) m) :=
  Path.stepChain (by
    induction m with
    | pure a => rfl
    | op i p k ih => exact _root_.congrArg (op i p) (funext ih))

/-- `map` is `bind` followed by `pure`. -/
noncomputable def map_via_bind (f : α → β) (m : FreeEff α) :
    Path (map f m) (bind m (fun a => pure (f a))) :=
  Path.stepChain (by
    induction m with
    | pure a => rfl
    | op i p k ih => exact _root_.congrArg (op i p) (funext ih))

end FreeEff

/-! ## Handlers -/

/-- A handler interprets values (`retClause`) and operations (`opClause`) in
`β`. The last argument of `opClause` is the handled continuation. -/
structure Handler (α : Type u) (β : Type v) where
  retClause : α → β
  opClause : Nat → Nat → (Nat → β) → β

namespace Handler

/-- Run a computation under a handler: the fold over the tree. -/
noncomputable def run {α : Type u} {β : Type v} (h : Handler α β) : FreeEff α → β
  | .pure a => h.retClause a
  | .op i p k => h.opClause i p (fun r => run h (k r))

/-- Handling `bind m f` is handling `m` with the same operation clauses and the
return clause `fun a => h.run (f a)`. -/
noncomputable def run_bind {α β : Type u} {γ : Type v} (h : Handler β γ)
    (m : FreeEff α) (f : α → FreeEff β) :
    Path (h.run (m.bind f))
      (({ retClause := fun a => h.run (f a), opClause := h.opClause } : Handler α γ).run m) :=
  Path.stepChain (by
    induction m with
    | pure a => rfl
    | op i p k ih => exact _root_.congrArg (h.opClause i p) (funext ih))

end Handler

/-! ## State -/

variable {α β : Type u}

/-- Operation 0: read the state. -/
noncomputable def get (k : Nat → FreeEff α) : FreeEff α :=
  .op 0 0 k

/-- Operation 1: replace the state by `s`, then continue with `m`. -/
noncomputable def put (s : Nat) (m : FreeEff α) : FreeEff α :=
  .op 1 s (fun _ => m)

/-- The state handler: a computation becomes a function of the initial state
that returns the value and the final state. Operations other than `get` and
`put` answer 0 and leave the state alone. -/
noncomputable def stateHandler (α : Type u) : Handler α (Nat → α × Nat) where
  retClause := fun a s => (a, s)
  opClause := fun i p k s =>
    match i with
    | 0 => k s s
    | 1 => k 0 p
    | _ => k 0 s

/-- Reading after writing `s` answers `s`. -/
noncomputable def put_get (s : Nat) (k : Nat → FreeEff α) :
    Path ((stateHandler α).run (put s (get k))) ((stateHandler α).run (put s (k s))) :=
  Path.stepChain rfl

/-- The second of two writes wins. -/
noncomputable def put_put (s t : Nat) (m : FreeEff α) :
    Path ((stateHandler α).run (put s (put t m))) ((stateHandler α).run (put t m)) :=
  Path.stepChain rfl

/-- Writing back what was read changes nothing. -/
noncomputable def get_put (m : FreeEff α) :
    Path ((stateHandler α).run (get (fun s => put s m))) ((stateHandler α).run m) :=
  Path.stepChain rfl

/-- Two reads in a row give the same answer. -/
noncomputable def get_get (k : Nat → Nat → FreeEff α) :
    Path ((stateHandler α).run (get (fun s => get (k s))))
      ((stateHandler α).run (get (fun s => k s s))) :=
  Path.stepChain rfl

/-- Writing 1 and then 2 and reading, from state 0, gives 2 and leaves 2. -/
noncomputable def put_put_get_example :
    Path ((stateHandler Nat).run (put 1 (put 2 (get .pure))) 0) (2, 2) :=
  Path.stepChain rfl

/-! ## Exceptions -/

/-- Operation 0 read as raising an exception; `k` is what would come next. -/
noncomputable def raise (k : Nat → FreeEff α) : FreeEff α :=
  .op 0 0 k

/-- The exception handler: a raise returns `d` without calling the
continuation. Other operations answer 0. -/
noncomputable def exceptionHandler (d : β) : Handler β β where
  retClause := fun b => b
  opClause := fun i _ k =>
    match i with
    | 0 => d
    | _ => k 0

/-- Nothing after a raise is run: the result is `d`, whatever the continuation
of the raise and whatever is bound after it. -/
noncomputable def run_raise_bind (d : β) (k : Nat → FreeEff α) (f : α → FreeEff β) :
    Path ((exceptionHandler d).run ((raise k).bind f)) d :=
  Path.stepChain rfl

end EffectPaths
end Computation
end Path
end ComputationalPaths
