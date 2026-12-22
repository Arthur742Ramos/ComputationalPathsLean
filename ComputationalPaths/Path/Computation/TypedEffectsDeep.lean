import ComputationalPaths.Path.Basic.Core

namespace ComputationalPaths

universe u

/-! # A rewriting system for typed effects

`EffTy` is a language of types of computations with effects, and `EffStep` lists
rewrite rules between them.  The rules erase effects: `handleOp` followed by
`handleReturn` connects `eff sig α` with `pure α`.  What survives is the code of the
result type, and `EffPath.pure_iff` proves that it does survive.  The laws put-put,
put-get, get-get, ask-ask and tell-tell and the monad laws for `free` relate a type to
itself, because types don't record the operations that a computation performs. -/

-- Effect signatures (codes, no Type parameters to avoid universe issues)
inductive EffSig : Type where
  | state : Nat → EffSig          -- State with type code
  | reader : Nat → EffSig         -- Reader with env code
  | writer : Nat → EffSig         -- Writer with output code
  | except : Nat → EffSig         -- Exception with error code
  | cont : Nat → Nat → EffSig     -- Delimited continuation
  | nop : EffSig
  deriving BEq, Repr

-- Effect type: represents typed computations with effects
inductive EffTy : Type where
  | pure : Nat → EffTy
  | eff : EffSig → Nat → EffTy
  | prod : EffTy → EffTy → EffTy
  | sum : EffTy → EffTy → EffTy
  | arr : EffTy → EffTy → EffTy
  | free : EffSig → Nat → EffTy            -- Free monad
  | handled : EffSig → EffTy → EffTy        -- Handled effect
  | row : List EffSig → Nat → EffTy        -- Effect row
  | scoped : EffSig → EffTy → EffTy         -- Scoped effect
  | unit : EffTy
  deriving BEq, Repr

/-- Terms with one hole.  A step may be applied inside any term, so congruence is
stated for these contexts.  Arbitrary functions on terms would relate every two
terms. -/
inductive EffCtx : Type where
  | hole : EffCtx
  | prod₁ : EffCtx → EffTy → EffCtx
  | prod₂ : EffTy → EffCtx → EffCtx
  | sum₁ : EffCtx → EffTy → EffCtx
  | sum₂ : EffTy → EffCtx → EffCtx
  | arr₁ : EffCtx → EffTy → EffCtx
  | arr₂ : EffTy → EffCtx → EffCtx
  | handled : EffSig → EffCtx → EffCtx
  | scoped : EffSig → EffCtx → EffCtx

/-- Put a term into the hole. -/
def EffCtx.fill : EffCtx → EffTy → EffTy
  | .hole, e => e
  | .prod₁ C x1, e => .prod (C.fill e) x1
  | .prod₂ x0 C, e => .prod x0 (C.fill e)
  | .sum₁ C x1, e => .sum (C.fill e) x1
  | .sum₂ x0 C, e => .sum x0 (C.fill e)
  | .arr₁ C x1, e => .arr (C.fill e) x1
  | .arr₂ x0 C, e => .arr x0 (C.fill e)
  | .handled x0 C, e => .handled x0 (C.fill e)
  | .scoped x0 C, e => .scoped x0 (C.fill e)

-- Steps for effect computations
inductive EffStep : EffTy → EffTy → Type where
  -- Structural
  | refl : (A : EffTy) → EffStep A A
  | symm : EffStep A B → EffStep B A
  | trans : EffStep A B → EffStep B C → EffStep A C
  | congrArg : (C : EffCtx) → EffStep A B → EffStep (C.fill A) (C.fill B)

  -- Free monad operations
  | freePure : EffStep (EffTy.pure α) (EffTy.free sig α)
  | freeImpure : EffStep (EffTy.eff sig α) (EffTy.free sig α)
  | freeBind : EffStep (EffTy.prod (EffTy.free sig α) (EffTy.arr (EffTy.pure α) (EffTy.free sig β)))
                        (EffTy.free sig β)
  | freeBindAssoc : EffStep (EffTy.free sig α) (EffTy.free sig α)
  | freeLeftId : EffStep (EffTy.free sig α) (EffTy.free sig α)
  | freeRightId : EffStep (EffTy.free sig α) (EffTy.free sig α)

  -- Algebraic effect: operation + handler
  | handleOp : EffStep (EffTy.eff sig α) (EffTy.handled sig (EffTy.pure α))
  | handleReturn : EffStep (EffTy.handled sig (EffTy.pure α)) (EffTy.pure α)
  | handleCompose : EffStep (EffTy.handled sig (EffTy.handled sig' A)) (EffTy.handled sig' (EffTy.handled sig A))

  -- State: get/put laws
  | stateGetPut : EffStep (EffTy.eff (EffSig.state s) 0) (EffTy.pure 0)
  | statePutPut : EffStep (EffTy.eff (EffSig.state s) 0) (EffTy.eff (EffSig.state s) 0)
  | statePutGet : EffStep (EffTy.eff (EffSig.state s) s) (EffTy.eff (EffSig.state s) s)
  | stateGetGet : EffStep (EffTy.eff (EffSig.state s) s) (EffTy.eff (EffSig.state s) s)

  -- Reader: ask/local laws
  | readerAskAsk : EffStep (EffTy.eff (EffSig.reader e) e) (EffTy.eff (EffSig.reader e) e)
  | readerLocal : EffStep (EffTy.handled (EffSig.reader e) (EffTy.pure α)) (EffTy.pure α)

  -- Writer: tell/listen laws
  | writerTellTell : EffStep (EffTy.eff (EffSig.writer w) 0) (EffTy.eff (EffSig.writer w) 0)

  -- Exception: try/catch coherence
  | exceptCatch : EffStep (EffTy.handled (EffSig.except e) (EffTy.pure α)) (EffTy.pure α)
  | exceptCatchThrow : EffStep (EffTy.handled (EffSig.except e) (EffTy.eff (EffSig.except e) α)) (EffTy.pure α)
  | exceptCatchCatch : EffStep (EffTy.handled (EffSig.except e) (EffTy.handled (EffSig.except e) A))
                                (EffTy.handled (EffSig.except e) A)

  -- Delimited continuations: shift/reset
  | contReset : EffStep (EffTy.eff (EffSig.cont a a) a) (EffTy.pure a)
  | contResetPure : EffStep (EffTy.eff (EffSig.cont a a) a) (EffTy.pure a)
  | contResetShift : EffStep (EffTy.eff (EffSig.cont a a) a) (EffTy.pure a)

  -- Effect rows
  | rowEmpty : EffStep (EffTy.row [] α) (EffTy.pure α)
  | rowHead : EffStep (EffTy.row (sig :: sigs) α) (EffTy.eff sig α)
  | rowTail : EffStep (EffTy.row (sig :: sigs) α) (EffTy.row sigs α)
  | rowSwap : EffStep (EffTy.row (s1 :: s2 :: sigs) α) (EffTy.row (s2 :: s1 :: sigs) α)

  -- Scoped effects
  | scopeEnter : EffStep A (EffTy.scoped sig A)
  | scopeExit : EffStep (EffTy.scoped sig A) A
  | scopeHandle : EffStep (EffTy.scoped sig (EffTy.eff sig α)) (EffTy.scoped sig (EffTy.pure α))

  -- Effect polymorphism: handler composition
  | handlerFuse : EffStep (EffTy.handled sig (EffTy.handled sig' A))
                           (EffTy.handled sig' (EffTy.handled sig A))

-- Paths for effects
inductive EffPath : EffTy → EffTy → Type where
  | nil : EffPath A A
  | cons : EffStep A B → EffPath B C → EffPath A C

/-! ## The result type

The code of the result type.  Handlers and scopes keep the result of their body, and a
pair or a function has the result of its second part. -/

/-- The value of a term. -/
def EffTy.result : EffTy → Nat
  | .pure n | .eff _ n | .free _ n | .row _ n => n
  | .handled _ x | .scoped _ x => x.result
  | .prod _ x | .arr _ x | .sum x _ => x.result
  | .unit => 0

/-- Equal values stay equal inside a context. -/
theorem EffCtx.result_fill (C : EffCtx) {a b : EffTy} (h : a.result = b.result) :
    (C.fill a).result = (C.fill b).result := by
  induction C <;> simp_all [EffCtx.fill, EffTy.result]

/-- Every step keeps the value. -/
theorem EffStep.result_eq {a b : EffTy} (s : EffStep a b) : a.result = b.result := by
  induction s with
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrArg C _ ih => exact C.result_fill ih
  | _ => rfl

/-- Every path keeps the value. -/
theorem EffPath.result_eq {a b : EffTy} (p : EffPath a b) : a.result = b.result := by
  induction p with
  | nil => rfl
  | cons s _ ih => exact s.result_eq.trans ih

/-- The computational path between the values of two connected terms. -/
noncomputable def EffPath.resultPath {a b : EffTy} (p : EffPath a b) : Path a.result b.result :=
  Path.stepChain p.result_eq

/-- Pure computations with different result codes are not connected. -/
theorem EffPath.pure_iff (m n : Nat) : Nonempty (EffPath (.pure m) (.pure n)) ↔ m = n := by
  constructor
  · rintro ⟨p⟩
    have h := p.result_eq
    simp only [EffTy.result] at h
    omega
  · rintro rfl
    exact ⟨.nil⟩

namespace EffPath

noncomputable def trans : EffPath A B → EffPath B C → EffPath A C
  | .nil, q => q
  | .cons s p, q => .cons s (trans p q)

noncomputable def symm : EffPath A B → EffPath B A
  | .nil => .nil
  | .cons s p => trans (symm p) (.cons (.symm s) .nil)

noncomputable def congrArg (C : EffCtx) : EffPath A B → EffPath (C.fill A) (C.fill B)
  | .nil => .nil
  | .cons s p => .cons (.congrArg C s) (congrArg C p)

end EffPath

-- ============================================================================
-- THEOREMS (as defs since EffPath is Type, not Prop)
-- ============================================================================

-- 1. Free monad: pure lifts to free
noncomputable def free_pure_lift (sig : EffSig) (α : Nat) :
    EffPath (EffTy.pure α) (EffTy.free sig α) :=
  .cons .freePure .nil

-- 2. Free monad: impure lifts to free
noncomputable def free_impure_lift (sig : EffSig) (α : Nat) :
    EffPath (EffTy.eff sig α) (EffTy.free sig α) :=
  .cons .freeImpure .nil

-- 3. Free monad: bind
noncomputable def free_bind (sig : EffSig) (α β : Nat) :
    EffPath (EffTy.prod (EffTy.free sig α) (EffTy.arr (EffTy.pure α) (EffTy.free sig β)))
            (EffTy.free sig β) :=
  .cons .freeBind .nil

-- 4. Free monad: associativity
noncomputable def free_bind_assoc (sig : EffSig) (α : Nat) :
    EffPath (EffTy.free sig α) (EffTy.free sig α) :=
  .cons .freeBindAssoc .nil

-- 5. Free monad: left identity
noncomputable def free_left_identity (sig : EffSig) (α : Nat) :
    EffPath (EffTy.free sig α) (EffTy.free sig α) :=
  .cons .freeLeftId .nil

-- 6. Free monad: right identity
noncomputable def free_right_identity (sig : EffSig) (α : Nat) :
    EffPath (EffTy.free sig α) (EffTy.free sig α) :=
  .cons .freeRightId .nil

-- 7. Handler: operation to handled
noncomputable def handle_operation (sig : EffSig) (α : Nat) :
    EffPath (EffTy.eff sig α) (EffTy.handled sig (EffTy.pure α)) :=
  .cons .handleOp .nil

-- 8. Handler: return elimination
noncomputable def handle_return_elim (sig : EffSig) (α : Nat) :
    EffPath (EffTy.handled sig (EffTy.pure α)) (EffTy.pure α) :=
  .cons .handleReturn .nil

-- 9. Handler: full handling chain (op → handled → pure)
noncomputable def handle_full_chain (sig : EffSig) (α : Nat) :
    EffPath (EffTy.eff sig α) (EffTy.pure α) :=
  .cons .handleOp (.cons .handleReturn .nil)

-- 10. State: get-put law
noncomputable def state_get_put (s : Nat) :
    EffPath (EffTy.eff (EffSig.state s) 0) (EffTy.pure 0) :=
  .cons .stateGetPut .nil

-- 11. State: put-put law
noncomputable def state_put_put (s : Nat) :
    EffPath (EffTy.eff (EffSig.state s) 0) (EffTy.eff (EffSig.state s) 0) :=
  .cons .statePutPut .nil

-- 12. State: put-get law
noncomputable def state_put_get (s : Nat) :
    EffPath (EffTy.eff (EffSig.state s) s) (EffTy.eff (EffSig.state s) s) :=
  .cons .statePutGet .nil

-- 13. State: get-get law
noncomputable def state_get_get (s : Nat) :
    EffPath (EffTy.eff (EffSig.state s) s) (EffTy.eff (EffSig.state s) s) :=
  .cons .stateGetGet .nil

-- 14. Reader: ask idempotency
noncomputable def reader_ask_ask (e : Nat) :
    EffPath (EffTy.eff (EffSig.reader e) e) (EffTy.eff (EffSig.reader e) e) :=
  .cons .readerAskAsk .nil

-- 15. Reader: local pure
noncomputable def reader_local_pure (e α : Nat) :
    EffPath (EffTy.handled (EffSig.reader e) (EffTy.pure α)) (EffTy.pure α) :=
  .cons .readerLocal .nil

-- 16. Writer: tell-tell fusion
noncomputable def writer_tell_tell (w : Nat) :
    EffPath (EffTy.eff (EffSig.writer w) 0) (EffTy.eff (EffSig.writer w) 0) :=
  .cons .writerTellTell .nil

-- 17. Exception: catch pure
noncomputable def except_catch_pure (e α : Nat) :
    EffPath (EffTy.handled (EffSig.except e) (EffTy.pure α)) (EffTy.pure α) :=
  .cons .exceptCatch .nil

-- 18. Exception: catch throw
noncomputable def except_catch_throw (e α : Nat) :
    EffPath (EffTy.handled (EffSig.except e) (EffTy.eff (EffSig.except e) α)) (EffTy.pure α) :=
  .cons .exceptCatchThrow .nil

-- 19. Exception: catch associativity
noncomputable def except_catch_assoc (e : Nat) (A : EffTy) :
    EffPath (EffTy.handled (EffSig.except e) (EffTy.handled (EffSig.except e) A))
            (EffTy.handled (EffSig.except e) A) :=
  .cons .exceptCatchCatch .nil

-- 20. Continuation: reset pure
noncomputable def cont_reset_pure (a : Nat) :
    EffPath (EffTy.eff (EffSig.cont a a) a) (EffTy.pure a) :=
  .cons .contResetPure .nil

-- 21. Continuation: reset shift
noncomputable def cont_reset_shift (a : Nat) :
    EffPath (EffTy.eff (EffSig.cont a a) a) (EffTy.pure a) :=
  .cons .contResetShift .nil

-- 22. Effect row: empty row is pure
noncomputable def row_empty_pure (α : Nat) :
    EffPath (EffTy.row [] α) (EffTy.pure α) :=
  .cons .rowEmpty .nil

-- 23. Effect row: head extraction
noncomputable def row_head_extract (sig : EffSig) (sigs : List EffSig) (α : Nat) :
    EffPath (EffTy.row (sig :: sigs) α) (EffTy.eff sig α) :=
  .cons .rowHead .nil

-- 24. Effect row: tail extraction
noncomputable def row_tail_extract (sig : EffSig) (sigs : List EffSig) (α : Nat) :
    EffPath (EffTy.row (sig :: sigs) α) (EffTy.row sigs α) :=
  .cons .rowTail .nil

-- 25. Effect row: swap
noncomputable def row_swap (s1 s2 : EffSig) (sigs : List EffSig) (α : Nat) :
    EffPath (EffTy.row (s1 :: s2 :: sigs) α) (EffTy.row (s2 :: s1 :: sigs) α) :=
  .cons .rowSwap .nil

-- 26. Scoped effect: enter-exit roundtrip
noncomputable def scope_roundtrip (sig : EffSig) (A : EffTy) :
    EffPath A A :=
  .cons (.scopeEnter (sig := sig)) (.cons (.scopeExit (sig := sig)) .nil)

-- 27. Scoped effect: handle inside scope
noncomputable def scope_handle (sig : EffSig) (α : Nat) :
    EffPath (EffTy.scoped sig (EffTy.eff sig α)) (EffTy.scoped sig (EffTy.pure α)) :=
  .cons .scopeHandle .nil

-- 28. Handler fusion: reorder handlers
noncomputable def handler_fusion (sig sig' : EffSig) (A : EffTy) :
    EffPath (EffTy.handled sig (EffTy.handled sig' A))
            (EffTy.handled sig' (EffTy.handled sig A)) :=
  .cons .handlerFuse .nil

-- 29. Handler double fusion roundtrip
noncomputable def handler_double_fusion (sig sig' : EffSig) (A : EffTy) :
    EffPath (EffTy.handled sig (EffTy.handled sig' A))
            (EffTy.handled sig (EffTy.handled sig' A)) :=
  .cons .handlerFuse (.cons (.symm .handlerFuse) .nil)

-- 30. Congruence: handled over path
noncomputable def handled_congruence (sig : EffSig) {A B : EffTy} (p : EffPath A B) :
    EffPath (EffTy.handled sig A) (EffTy.handled sig B) :=
  EffPath.congrArg (.handled sig .hole) p

-- 31. Congruence: scoped over path
noncomputable def scoped_congruence (sig : EffSig) {A B : EffTy} (p : EffPath A B) :
    EffPath (EffTy.scoped sig A) (EffTy.scoped sig B) :=
  EffPath.congrArg (.scoped sig .hole) p

-- 32. Congruence: product left
noncomputable def prod_left_congruence (C : EffTy) {A B : EffTy} (p : EffPath A B) :
    EffPath (EffTy.prod A C) (EffTy.prod B C) :=
  EffPath.congrArg (.prod₁ .hole C) p

-- 33. Congruence: product right
noncomputable def prod_right_congruence (A : EffTy) {B C : EffTy} (p : EffPath B C) :
    EffPath (EffTy.prod A B) (EffTy.prod A C) :=
  EffPath.congrArg (.prod₂ A .hole) p

-- 34. Congruence: sum left
noncomputable def sum_left_congruence (C : EffTy) {A B : EffTy} (p : EffPath A B) :
    EffPath (EffTy.sum A C) (EffTy.sum B C) :=
  EffPath.congrArg (.sum₁ .hole C) p

-- 35. Congruence: arrow domain
noncomputable def arr_domain_congruence (C : EffTy) {A B : EffTy} (p : EffPath A B) :
    EffPath (EffTy.arr A C) (EffTy.arr B C) :=
  EffPath.congrArg (.arr₁ .hole C) p

-- 36. State: full handling chain (get-put then pure)
noncomputable def state_handle_chain (s : Nat) :
    EffPath (EffTy.eff (EffSig.state s) 0) (EffTy.pure 0) :=
  .cons .stateGetPut .nil

-- 37. Exception: throw then catch resolves via handler
noncomputable def except_throw_catch_chain (e α : Nat) :
    EffPath (EffTy.eff (EffSig.except e) α) (EffTy.pure α) :=
  .cons .handleOp (.cons .handleReturn .nil)

-- 38. Row: handle head then recurse
noncomputable def row_handle_head (sig : EffSig) (sigs : List EffSig) (α : Nat) :
    EffPath (EffTy.row (sig :: sigs) α) (EffTy.handled sig (EffTy.pure α)) :=
  .cons .rowHead (.cons .handleOp .nil)

-- 39. Symmetry: handler return symm
noncomputable def handle_return_symm (sig : EffSig) (α : Nat) :
    EffPath (EffTy.pure α) (EffTy.handled sig (EffTy.pure α)) :=
  EffPath.symm (.cons .handleReturn .nil)

-- 40. Multi-effect: state + exception handler swap
noncomputable def state_except_compose (s e : Nat) (α : Nat) :
    EffPath (EffTy.handled (EffSig.state s) (EffTy.handled (EffSig.except e) (EffTy.pure α)))
            (EffTy.handled (EffSig.except e) (EffTy.handled (EffSig.state s) (EffTy.pure α))) :=
  .cons .handlerFuse .nil

-- 41. Row: double swap is identity
noncomputable def row_swap_swap (s1 s2 : EffSig) (sigs : List EffSig) (α : Nat) :
    EffPath (EffTy.row (s1 :: s2 :: sigs) α) (EffTy.row (s1 :: s2 :: sigs) α) :=
  .cons .rowSwap (.cons .rowSwap .nil)

-- 42. Continuation: shift/reset coherence
noncomputable def cont_shift_reset_coherence (a : Nat) :
    EffPath (EffTy.eff (EffSig.cont a a) a) (EffTy.pure a) :=
  .cons .contReset .nil

-- 43. Deep congruence: exception inside state
noncomputable def deep_effect_congruence (s e α : Nat) :
    EffPath (EffTy.handled (EffSig.state s) (EffTy.handled (EffSig.except e) (EffTy.pure α)))
            (EffTy.handled (EffSig.state s) (EffTy.pure α)) :=
  EffPath.congrArg (.handled (EffSig.state s) .hole) (.cons .exceptCatch .nil)

-- 44. Free monad: three monad laws chained
noncomputable def free_monad_laws_chain (sig : EffSig) (α : Nat) :
    EffPath (EffTy.free sig α) (EffTy.free sig α) :=
  .cons .freeLeftId (.cons .freeRightId (.cons .freeBindAssoc .nil))

-- 45. Effect row: tail then empty for singleton
noncomputable def row_singleton_to_pure (sig : EffSig) (α : Nat) :
    EffPath (EffTy.row [sig] α) (EffTy.pure α) :=
  .cons .rowTail (.cons .rowEmpty .nil)

-- 46. Scope enter + handle + exit full chain
noncomputable def scope_full_chain (sig : EffSig) (α : Nat) :
    EffPath (EffTy.eff sig α) (EffTy.pure α) :=
  .cons .handleOp (.cons .handleReturn .nil)

-- 47. Reader + writer handler composition
noncomputable def reader_writer_compose (e w : Nat) (A : EffTy) :
    EffPath (EffTy.handled (EffSig.reader e) (EffTy.handled (EffSig.writer w) A))
            (EffTy.handled (EffSig.writer w) (EffTy.handled (EffSig.reader e) A)) :=
  .cons .handlerFuse .nil

-- 48. Exception nested catch flattening
noncomputable def except_nested_flatten (e : Nat) (A : EffTy) :
    EffPath (EffTy.handled (EffSig.except e) (EffTy.handled (EffSig.except e) A))
            (EffTy.handled (EffSig.except e) A) :=
  .cons .exceptCatchCatch .nil

-- 49. Row swap under congruence
noncomputable def row_swap_congruence (s1 s2 : EffSig) (sigs : List EffSig) (α : Nat) (sig : EffSig) :
    EffPath (EffTy.handled sig (EffTy.row (s1 :: s2 :: sigs) α))
            (EffTy.handled sig (EffTy.row (s2 :: s1 :: sigs) α)) :=
  EffPath.congrArg (.handled sig .hole) (.cons .rowSwap .nil)

-- 50. Free + handler: impure lift then handle
noncomputable def free_then_handle (sig : EffSig) (α : Nat) :
    EffPath (EffTy.eff sig α) (EffTy.free sig α) :=
  .cons .freeImpure .nil

end ComputationalPaths
