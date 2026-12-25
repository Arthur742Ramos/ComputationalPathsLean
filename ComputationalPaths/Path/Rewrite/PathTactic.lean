/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Lean.Elab.Tactic
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Path Simplification Tactics

This module provides automation for proving RwEq goals using the computational
paths rewrite system.

`RwEq p q` lives in `Type`, so Lean's `simp` cannot rewrite with `RwEq` lemmas.
`path_simp`, `path_normalize`, `path_auto` and their variants therefore run a
small normalizer, defined below. It applies the rewrite lemmas of `RwEq.lean`
inside `trans`, `symm`, `congrArg`, `mapLeft`, `mapRight` and `map2`, and builds
the `RwEq` derivation as it goes. It never uses the collapse theorem `rweqAny`,
so a goal that does not follow from the listed rules is left open or fails.

## Tactics Provided

### Basic Tactics
- `path_simp`: Normalize both sides with the groupoid and `congrArg` rules
- `path_rfl`: Close RwEq goals that are reflexive
- `path_auto`: Close RwEq goals by normalization, congruence and hypotheses

### Transitivity Tactics
- `path_trans h`: Apply transitivity with intermediate path from hypothesis h
- `path_trans_via p`: Apply transitivity with explicit intermediate path p

### Congruence Tactics
- `path_congr_left h`: Apply congruence on left side of trans
- `path_congr_right h`: Apply congruence on right side of trans

### Structural Tactics
- `path_assoc`: Reassociate trans chains to the right
- `path_assoc_left`: Reassociate trans chains to the left

## Usage Examples

```lean
example (p : Path a a) : RwEq (trans refl p) p := by path_simp

example (h : RwEq p q) : RwEq (trans p r) (trans q r) := by
  path_congr_left h
```

## References

- Computational Paths paper (de Queiroz et al.)
- LND_EQ-TRS rewrite system
-/

namespace ComputationalPaths
namespace Path

/-! ## Notation for RwEq -/

/-- Notation `p ≈ q` for `RwEq p q` in path reasoning. -/
scoped infix:50 " ≈ " => RwEq

namespace Tactic

universe u

/-! ## The normalizer -/

namespace Normalizer

open Lean Meta Elab Tactic

/-- `(p · q)⁻¹ ≈ q⁻¹ · p⁻¹`. This is `rweq_symm_trans_congr`, proved directly from
the primitive step so that derivations do not depend on `Classical.choice`. -/
noncomputable def symm_trans {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
    RwEq (symm (trans p q)) (trans (symm q) (symm p)) :=
  rweq_of_step (Step.symm_trans_congr p q)

/-- Right-association, units, double inverses, and `symm`/`congrArg` pushed
inwards. -/
def normalizeRules : List Name :=
  [``rweq_tt, ``rweq_cmpA_refl_left, ``rweq_cmpA_refl_right, ``rweq_ss, ``rweq_sr,
   ``symm_trans, ``rweq_congrArg_refl, ``rweq_congrArg_trans,
   ``rweq_congrArg_symm]

/-- `p · (p⁻¹ · q) ≈ q`. -/
noncomputable def cancel_left {A : Type u} {a b c : A} (p : Path a b) (q : Path a c) :
    RwEq (trans p (trans (symm p) q)) q :=
  rweq_of_step (Step.trans_cancel_left p q)

/-- `p⁻¹ · (p · q) ≈ q`. -/
noncomputable def cancel_right {A : Type u} {a b c : A} (p : Path a b) (q : Path b c) :
    RwEq (trans (symm p) (trans p q)) q :=
  rweq_of_step (Step.trans_cancel_right p q)

/-- `normalizeRules` together with inverse cancellation, also inside a chain. -/
def simpRules : List Name :=
  normalizeRules ++ [``rweq_cmpA_inv_left, ``rweq_cmpA_inv_right,
    ``cancel_left, ``cancel_right]

/-- A one-step trace of a reflexive equality. This is `rweq_transport_refl_beta`
for a constant family, stated separately because matching `stepChain _` alone
does not determine the family. -/
noncomputable def stepChain_refl {A : Type u} {a : A} (h : a = a) :
    RwEq (stepChain h) (refl a) :=
  rweq_transport_refl_beta (B := fun _ : PUnit => A) (a := PUnit.unit) a

/-- Beta rules for products, sigma types, functions, sums and transport. -/
def betaRules : List Name :=
  [``rweq_prod_fst_beta, ``rweq_prod_snd_beta, ``rweq_prod_rec_beta,
   ``rweq_fst_prodMk, ``rweq_snd_prodMk,
   ``rweq_sigma_fst_beta, ``rweq_sigma_snd_beta, ``rweq_fun_app_beta,
   ``rweq_sum_rec_inl_beta, ``rweq_sum_rec_inr_beta,
   ``rweq_apd_refl, ``rweq_transport_refl_beta, ``stepChain_refl]

/-- Eta rules for products, sigma types and functions. -/
def etaRules : List Name :=
  [``rweq_prod_eta, ``rweq_sigma_eta, ``rweq_fun_eta]

/-- Every rule `path_auto` uses. Beta and eta come first, so that a redex is
found before `congrArg` is pushed through it. -/
def autoRules : List Name :=
  betaRules ++ etaRules ++ [``rweq_sigmaMk_refl, ``rweq_congrArg_const,
    ``rweq_mapLeft_refl, ``rweq_mapLeft_trans, ``rweq_mapLeft_symm,
    ``rweq_mapRight_refl, ``rweq_mapRight_trans, ``rweq_mapRight_symm] ++ simpRules

/-- Shorthands for a core path operation. The normalizer unfolds them, in goals and
in rules, so that a rule applies however the path is written. -/
def shorthands : List Name :=
  [``Path.cmpA, ``Path.invA, ``Path.fst, ``Path.snd, ``Path.prodMk, ``Path.sigmaFst,
   ``Path.app, ``Path.inlCongr, ``Path.inrCongr, ``Step.refl, ``Step.symm, ``Step.trans]

/-- Unfold the `shorthands` in `e`. -/
def unfoldShorthands (e : Expr) : MetaM Expr := do
  deltaExpand (← instantiateMVars e) shorthands.contains

/-- The two sides of an `RwEq` proposition. -/
def sides? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← whnfR (← instantiateMVars e)
  if e.isAppOfArity ``RwEq 5 then return some (e.getArg! 3, e.getArg! 4) else return none

/-- Rewrite `e` at its root with `rule`, read from left to right. A rule is a
local derivation or the name of a lemma. -/
def rewriteRoot? (e : Expr) (rule : Expr ⊕ Name) : MetaM (Option (Expr × Expr)) :=
  withNewMCtxDepth do
    let rule ← match rule with
      | .inl h => pure h
      | .inr n => mkConstWithFreshMVarLevels n
    let (args, _, type) ← forallMetaTelescope (← inferType rule)
    let some (lhs, rhs) ← sides? type | return none
    unless ← withReducible (isDefEq (← unfoldShorthands lhs) e) do return none
    let rhs := (← unfoldShorthands rhs).headBeta
    let proof ← instantiateMVars (mkAppN rule args)
    if rhs.hasExprMVar || proof.hasExprMVar then return none
    return some (rhs, proof)

/-- State of one normalization. -/
structure State where
  /-- How many more rewrites with hypotheses are allowed, since those can loop. The
  named rules always terminate, so they are not counted. -/
  fuel : Nat := 1000
  /-- Paths already known to be in normal form. -/
  normal : Std.HashSet Expr := {}

/-- A rule with the head symbol of its left side, if that is a constant. -/
abbrev Rule := Option Name × (Expr ⊕ Name)

/-- Find the head symbol of the left side of a rule. -/
def mkRule (rule : Expr ⊕ Name) : MetaM Rule := do
  let e ← match rule with
    | .inl h => pure h
    | .inr n => mkConstWithFreshMVarLevels n
  let (_, _, type) ← forallMetaTelescope (← inferType e)
  let some (lhs, _) ← sides? type | throwError "not a path rule: {e}"
  return ((← unfoldShorthands lhs).getAppFn.constName?, rule)

/-- Compose two optional derivations. `none` is reflexivity. -/
def compose : Option Expr → Option Expr → MetaM (Option Expr)
  | none, q => return q
  | p, none => return p
  | some p, some q => return some (← mkAppM ``rweq_trans #[p, q])

/-- Normalize a path whose shorthands are unfolded. Returns the normal form and a
derivation, or `none` for the derivation if nothing changed. -/
partial def normalizeWith (rules : List Rule) (e : Expr) :
    StateRefT State MetaM (Expr × Option Expr) := withIncRecDepth do
  if (← get).normal.contains e then return (e, none)
  /- Rewrite at the root before going inside. This reassociates a left-nested chain
  in linearly many steps, and finds an eta redex before its parts are rewritten.
  With hypotheses, use only those and the beta and eta rules here: a groupoid rule
  could break up or cancel a subpath that a hypothesis matches. -/
  let first := if rules.any (·.2.isLeft) then
    rules.filter fun (_, rule) => match rule with
      | .inl _ => true
      | .inr n => betaRules.contains n || etaRules.contains n
    else rules
  let mut (e, proof) := (e, none)
  repeat
    let some (e', step) ← root first e | break
    e := e'
    proof ← compose proof (some step)
  let (e₁, rest) ← inside e
  e := e₁
  proof ← compose proof rest
  repeat
    let some (e', step) ← root rules e | break
    let (e'', rest) ← inside e'
    e := e''
    proof ← compose proof (← compose (some step) rest)
  modify fun s => { s with normal := s.normal.insert e }
  return (e, proof)
where
  /-- Apply the first matching rule at the root of `e`. -/
  root (rules : List Rule) (e : Expr) : StateRefT State MetaM (Option (Expr × Expr)) := do
    let head := e.getAppFn.constName?
    for (ruleHead, rule) in rules do
      unless ruleHead.isNone || ruleHead == head do continue
      let some result ← rewriteRoot? e rule | continue
      if rule.isLeft then
        if (← get).fuel == 0 then
          throwError "path normalization did not terminate; do the hypotheses form a loop?"
        modify fun s => { s with fuel := s.fuel - 1 }
      return some result
    return none
  /-- Normalize the immediate subpaths of `e`. -/
  inside (e : Expr) : StateRefT State MetaM (Expr × Option Expr) := do
    let args := e.getAppArgs
    /- Rebuild `e` after normalizing the arguments at `positions`; `build` takes
    the derivations. If the lemma does not apply (some need both types in one
    universe), leave `e` alone. -/
    let congr (positions : List Nat) (build : List Expr → MetaM Expr) := do
      let results ← positions.mapM fun i => normalizeWith rules args[i]!
      if results.all (·.2.isNone) then return (e, none)
      let proofs ← (positions.zip results).mapM fun (i, _, proof?) =>
        match proof? with
        | some proof => pure proof
        | none => mkAppM ``RwEq.refl #[args[i]!]
      let e' := mkAppN e.getAppFn <|
        (positions.zip results).foldl (fun args (i, new, _) => args.set! i new) args
      match ← (observing? (build proofs) : MetaM (Option Expr)) with
      | some proof => return (e', some proof)
      | none => return (e, none)
    match e.getAppFn.constName?, args.size with
    | some ``Path.trans, 6 => congr [4, 5] fun ps => mkAppM ``rweq_trans_congr ps.toArray
    | some ``Path.symm, 4 => congr [3] fun ps => mkAppM ``rweq_symm_congr ps.toArray
    | some ``Path.congrArg, 6 =>
      congr [5] fun ps => mkAppM ``rweq_congrArg_of_rweq (#[args[4]!] ++ ps)
    | some ``Path.mapLeft, 8 =>
      congr [6] fun ps => mkAppM ``rweq_mapLeft_of_rweq (#[args[3]!, args[7]!] ++ ps)
    | some ``Path.mapRight, 8 =>
      congr [7] fun ps => mkAppM ``rweq_mapRight_of_rweq (#[args[3]!, args[4]!] ++ ps)
    | some ``Path.map2, 10 =>
      congr [8, 9] fun ps => mkAppM ``rweq_map2_of_rweq (#[args[3]!] ++ ps)
    | _, _ => return (e, none)

/-- Normalize a path with `rules` (named lemmas) and `hyps` (local derivations). -/
def normalize (rules : List Name) (hyps : List Expr) (e : Expr) :
    MetaM (Expr × Option Expr) := do
  let rules ← (hyps.map Sum.inl ++ rules.map Sum.inr).mapM mkRule
  (normalizeWith rules (← unfoldShorthands e)).run' {}

/-- The local hypotheses of type `RwEq _ _`, with both sides normalized. Those
whose sides then agree are dropped: they say nothing, and as rules they loop. -/
def hypotheses (rules : List Name) : MetaM (List Expr) := do
  let mut found := []
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (p, q) ← sides? decl.type | continue
    let (p', hp) ← normalize rules [] p
    let (q', hq) ← normalize rules [] q
    if ← withReducible (isDefEq p' q') then continue
    let back ← hp.mapM fun h => mkAppM ``rweq_symm #[h]
    if let some proof ← compose (← compose back (some decl.toExpr)) hq then
      found := found ++ [← mkExpectedTypeHint proof (← mkAppM ``RwEq #[p', q'])]
  return found

/-- Close a goal `RwEq p q` whose sides are equal without unfolding definitions. -/
def closeRefl (goal : MVarId) : MetaM Bool := goal.withContext do
  let some (p, q) ← sides? (← goal.getType) | return false
  unless ← withReducible (isDefEq p q) do return false
  goal.assign (← mkAppM ``RwEq.refl #[p])
  return true

/-- Close a goal `RwEq p q` whose sides are definitionally equal. Unfolding two
long chains can be very slow, so this gives up after a tenth of the default
heartbeat limit. -/
def closeByUnfolding (goal : MVarId) : MetaM Bool := goal.withContext do
  let some (p, q) ← sides? (← goal.getType) | return false
  let saved ← saveState
  let equal ← tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context
      ({ · with maxHeartbeats := 20000 * 1000 }) <| withDefault (isDefEq p q))
    fun _ => return false
  unless equal do saved.restore; return false
  goal.assign (← mkAppM ``RwEq.refl #[p])
  return true

/-- Replace the goal `RwEq p q` by the same goal between normal forms. Also returns
whether a rule applied. -/
def normalizeGoal (rules : List Name) (hyps : List Expr) (goal : MVarId) :
    MetaM (MVarId × Bool) := goal.withContext do
  let some (p, q) ← sides? (← goal.getType)
    | throwError "the goal is not of the form `RwEq p q`"
  let (p', hp) ← normalize rules hyps p
  let (q', hq) ← normalize rules hyps q
  let new ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``RwEq #[p', q']) (← goal.getTag)
  let back ← hq.mapM fun h => mkAppM ``rweq_symm #[h]
  let some proof ← compose (← compose hp (some new)) back | unreachable!
  goal.assign proof
  return (new.mvarId!, hp.isSome || hq.isSome)

/-- Report running out of recursion depth as an ordinary error, which `first` and
`try` can recover from. -/
def catchDepth {α : Type} (x : TacticM α) : TacticM α :=
  tryCatchRuntimeEx x fun ex => do
    if ex.isMaxRecDepth then
      throwError "path normalization went too deep; do the hypotheses form a loop, or \
        is the path very long? In the second case, raise `maxRecDepth`."
    throw ex

/-- Normalize the main goal, closing it if the two sides become equal. Fails if
there is nothing to do. -/
def run (rules : List Name) (useHyps : Bool := false) : TacticM Unit := catchDepth do
  let goal ← getMainGoal
  if ← closeRefl goal then replaceMainGoal []; return
  let saved ← Tactic.saveState
  let hyps ← goal.withContext do if useHyps then hypotheses rules else pure []
  let (new, changed) ← normalizeGoal rules hyps goal
  if ← closeRefl new then replaceMainGoal []; return
  let normalized ← Tactic.saveState
  saved.restore
  if ← closeByUnfolding goal then replaceMainGoal []; return
  unless changed do throwError "no path rule applies to the goal{indentD goal}"
  normalized.restore
  replaceMainGoal [new]

/-- The congruence lemmas `solve` may go through. -/
def congruences : List Name :=
  [``rweq_trans_congr, ``rweq_symm_congr, ``rweq_congrArg_of_rweq,
   ``rweq_mapLeft_of_rweq, ``rweq_mapRight_of_rweq, ``rweq_map2_of_rweq]

/-- Close `goal` by reflexivity, one of `hyps` in either direction, or
congruence. With `rules`, normalize the goal and the hypotheses and try once more. -/
partial def solve (hyps : List Expr) (rules? : Option (List Name × List Expr))
    (goal : MVarId) : MetaM Bool := withIncRecDepth <| goal.withContext do
  if ← closeRefl goal then return true
  let target ← instantiateMVars (← goal.getType)
  for h in hyps do
    for proof in [h, ← mkAppM ``rweq_symm #[h]] do
      if ← withReducible (isDefEq target (← inferType proof)) then
        goal.assign proof
        return true
  for lemmaName in congruences do
    let saved ← saveState
    let some goals ← observing? (withReducible
      (goal.apply (← mkConstWithFreshMVarLevels lemmaName)))
      | continue
    if ← goals.allM (solve hyps none) then return true
    saved.restore
  let some (rules, rewriteHyps) := rules? | return false
  let (new, _) ← normalizeGoal rules rewriteHyps goal
  let normalized ← new.withContext (hypotheses rules)
  solve (hyps ++ normalized) none new

/-- Close the main goal with `solve`, or fail. With `rewriteHyps`, hypotheses are
also used as rewrite rules, from left to right. -/
def runAuto (rewriteHyps : Bool) : TacticM Unit := catchDepth do
  let goal ← getMainGoal
  let solved ← goal.withContext do
    let mut hyps := []
    for decl in ← getLCtx do
      if !decl.isImplementationDetail && (← sides? decl.type).isSome then
        hyps := hyps ++ [decl.toExpr]
    let rules ← if rewriteHyps then hypotheses autoRules else pure []
    let saved ← saveState
    if ← solve hyps (some (autoRules, rules)) goal then return true
    saved.restore
    closeByUnfolding goal
  unless solved do throwError "path automation could not close the goal{indentD goal}"
  replaceMainGoal []

end Normalizer

/-! ## Basic Tactics -/

/-- `path_rfl` closes RwEq goals that are reflexive (p = p). -/
macro "path_rfl" : tactic => `(tactic| exact RwEq.refl _)

/-- `path_symm` transforms `RwEq p q` to `RwEq q p`. -/
macro "path_symm" : tactic => `(tactic| apply rweq_symm)

/-! ## Transitivity Tactics -/

/-- `path_trans h` applies transitivity using hypothesis h.
    If goal is `RwEq p r` and `h : RwEq p q`, produces goal `RwEq q r`.
    If goal is `RwEq p r` and `h : RwEq q r`, produces goal `RwEq p q`. -/
macro "path_trans" h:term : tactic =>
  `(tactic| first
    | exact rweq_trans $h (by assumption)
    | exact rweq_trans (by assumption) $h
    | apply rweq_trans $h
    | apply rweq_trans _ $h)

/-- `path_trans_via p` applies transitivity with explicit intermediate path p.
    Transforms goal `RwEq a c` into goals `RwEq a p` and `RwEq p c`. -/
macro "path_trans_via" p:term : tactic =>
  `(tactic| apply rweq_trans (q := $p))

/-! ## Congruence Tactics -/

/-- `path_congr_left h` applies left congruence.
    If goal is `RwEq (trans p r) (trans q r)` and `h : RwEq p q`, closes the goal. -/
macro "path_congr_left" h:term : tactic =>
  `(tactic| exact rweq_trans_congr_left _ $h)

/-- `path_congr_right h` applies right congruence.
    If goal is `RwEq (trans r p) (trans r q)` and `h : RwEq p q`, closes the goal. -/
macro "path_congr_right" h:term : tactic =>
  `(tactic| exact rweq_trans_congr_right _ $h)

/-- `path_congr h1, h2` applies congruence on both sides.
    If goal is `RwEq (trans p q) (trans p' q')`, uses h1 for left and h2 for right. -/
macro "path_congr" h1:term "," h2:term : tactic =>
  `(tactic| exact rweq_trans_congr $h1 $h2)

/-! ## Structural Tactics -/

/-- `path_assoc` reassociates a trans chain to the right.
    Transforms `RwEq (trans (trans p q) r) t` to use `RwEq (trans p (trans q r)) t`. -/
macro "path_assoc" : tactic =>
  `(tactic| first
    | exact (rweq_tt _ _ _)
    | apply rweq_trans (rweq_tt _ _ _))

/-- `path_assoc_left` reassociates a trans chain to the left.
    Transforms `RwEq (trans p (trans q r)) t` to use `RwEq (trans (trans p q) r) t`. -/
macro "path_assoc_left" : tactic =>
  `(tactic| first
    | exact (rweq_symm (rweq_tt _ _ _))
    | apply rweq_trans (rweq_symm (rweq_tt _ _ _)))

/-- `path_unit_left` eliminates a left unit (refl · p ≈ p). -/
macro "path_unit_left" : tactic =>
  `(tactic| first
    | exact (rweq_cmpA_refl_left _)
    | apply rweq_trans (rweq_cmpA_refl_left _))

/-- `path_unit_right` eliminates a right unit (p · refl ≈ p). -/
macro "path_unit_right" : tactic =>
  `(tactic| first
    | exact (rweq_cmpA_refl_right _)
    | apply rweq_trans (rweq_cmpA_refl_right _))

/-- `path_cancel_left` applies left inverse cancellation (p⁻¹ · p ≈ refl). -/
macro "path_cancel_left" : tactic =>
  `(tactic| first
    | exact (rweq_cmpA_inv_left _)
    | apply rweq_trans (rweq_cmpA_inv_left _))

/-- `path_cancel_right` applies right inverse cancellation (p · p⁻¹ ≈ refl). -/
macro "path_cancel_right" : tactic =>
  `(tactic| first
    | exact (rweq_cmpA_inv_right _)
    | apply rweq_trans (rweq_cmpA_inv_right _))

/-- `path_inv_inv` applies double inverse: σ(σ(p)) ≈ p. -/
macro "path_inv_inv" : tactic =>
  `(tactic| first
    | exact (rweq_ss _)
    | apply rweq_trans (rweq_ss _))

/-- `path_symm_refl` applies symm of refl: σ(ρ) ≈ ρ. -/
macro "path_symm_refl" : tactic =>
  `(tactic| first
    | exact (rweq_sr _)
    | apply rweq_trans (rweq_sr _))

/-- `path_inv_distr` applies distribution of symm over trans: σ(p · q) ≈ σ(q) · σ(p). -/
macro "path_inv_distr" : tactic =>
  `(tactic| first
    | exact rweq_symm_trans_congr
    | apply rweq_trans rweq_symm_trans_congr)

/-- `path_congr_symm h` applies symm congruence: if h : RwEq p q, then RwEq (symm p) (symm q). -/
macro "path_congr_symm" h:term : tactic =>
  `(tactic| exact rweq_symm_congr $h)

/-- `path_congrArg f, h` applies congrArg congruence: if h : RwEq p q, then RwEq (congrArg f p)
(congrArg f q). -/
macro "path_congrArg" f:term "," h:term : tactic =>
  `(tactic| exact rweq_congrArg_of_rweq $f $h)

/-- `path_simp` simplifies both sides of an RwEq goal, and closes it if they
    become equal. Otherwise it leaves the simplified goal. It fails if no rule
    applies.

    The rules are:
    - Unit laws: `trans (refl a) p ≈ p`, `trans p (refl b) ≈ p`
    - Inverse laws: `trans p (symm p) ≈ refl`, `trans (symm p) p ≈ refl`, also
      inside a longer chain
    - Associativity: `trans (trans p q) r ≈ trans p (trans q r)`
    - Inverses: `symm (symm p) ≈ p`, `symm (refl a) ≈ refl a`, and
      `symm (trans p q) ≈ trans (symm q) (symm p)`
    - `congrArg f` of `refl`, `trans` and `symm`

    They apply inside `trans`, `symm`, `congrArg`, `mapLeft`, `mapRight` and `map2`.
    The rules for `congrArg f` need the domain and codomain of `f` in one universe
    where the underlying lemma does. Shorthands such as `Path.fst`, `Path.app` and
    `Path.cmpA` are unfolded, also in the goal it leaves. -/
elab "path_simp" : tactic => Normalizer.run Normalizer.simpRules

/-- `path_simp_all` is `path_simp` that also rewrites with the hypotheses
    `h : RwEq p q` in the context, from `p` to `q`. It matches `p` as a whole
    subpath, and fails if the hypotheses rewrite in a loop. -/
elab "path_simp_all" : tactic => Normalizer.run Normalizer.simpRules (useHyps := true)

/-- `path_decide` attempts to close RwEq goals automatically by:
    1. Trying direct reflexivity
    2. Normalizing and comparing

    It fails if the normal forms differ. -/
macro "path_decide" : tactic =>
  `(tactic|
    first
    | exact RwEq.refl _
    | (path_simp; done))

/-! ## Advanced Tactics -/

/-- `path_auto` is the main automation tactic for RwEq goals. It closes the goal
    or fails.

    Strategy order:
    1. Reflexivity
    2. A hypothesis from the context, in either direction
    3. Congruence for `trans`, `symm`, `congrArg`, `mapLeft`, `mapRight` and
       `map2`, solving the parts in the same way
    4. Normalize the goal and the hypotheses with the rules of `path_simp`, the
       beta and eta rules, and the `mapLeft`/`mapRight` rules, then repeat 1-3

    It does not chain hypotheses by transitivity; `path_auto!` can. -/
elab "path_auto" : tactic => Normalizer.runAuto false

/-- `path_auto!` is `path_auto` that also rewrites with the hypotheses
    `h : RwEq p q`, from `p` to `q`, while normalizing. -/
elab "path_auto!" : tactic => Normalizer.runAuto true

/-! ## Normalization Tactics -/

/-- `path_normalize` puts both sides of an RwEq goal in a canonical form:
    - Right-associated trans chains: p · (q · r) instead of (p · q) · r
    - Units eliminated: refl · p → p, p · refl → p
    - Double inverses removed: symm (symm p) → p
    - `symm` and `congrArg` pushed inwards: symm (p · q) → symm q · symm p

    It closes the goal if the two sides become equal and fails if no rule applies.
    Unlike `path_simp`, it does not cancel p against symm p. -/
elab "path_normalize" : tactic => Normalizer.run Normalizer.normalizeRules

/-- `path_normalize_left` is `path_normalize` without reassociation, for goals
    whose chains should stay left-associated.

    Note: This only eliminates units and simplifies; for actual left-association
    use `path_assoc_left` repeatedly. -/
elab "path_normalize_left" : tactic =>
  Normalizer.run (Normalizer.normalizeRules.erase ``rweq_tt)

/-! ## Combined Transitivity-Congruence Tactics

These tactics combine transitivity with congruence, which is the most common
pattern in RwEq proofs. They correspond to:
- `apply rweq_trans (rweq_trans_congr_left q h)` - apply h in left position
- `apply rweq_trans (rweq_trans_congr_right p h)` - apply h in right position
-/

/-- `path_trans_congr_left h` transforms goal `RwEq (trans p q) t` using `h : RwEq p p'`
    to produce goal `RwEq (trans p' q) t`.

    This is the combined pattern: `apply rweq_trans (rweq_trans_congr_left q h)` -/
macro "path_trans_congr_left" h:term : tactic =>
  `(tactic| apply rweq_trans (rweq_trans_congr_left _ $h))

/-- `path_trans_congr_right h` transforms goal `RwEq (trans p q) t` using `h : RwEq q q'`
    to produce goal `RwEq (trans p q') t`.

    This is the combined pattern: `apply rweq_trans (rweq_trans_congr_right p h)` -/
macro "path_trans_congr_right" h:term : tactic =>
  `(tactic| apply rweq_trans (rweq_trans_congr_right _ $h))

/-- `path_both_eq h1, h2` closes goal `RwEq p q` when `h1 : RwEq p t` and `h2 : RwEq q t`
    for some common path t. The proof is `rweq_trans h1 (rweq_symm h2)`.

    This is a very common pattern when showing two expressions are equal by
    reducing both to the same normal form. -/
macro "path_both_eq" h1:term "," h2:term : tactic =>
  `(tactic| exact rweq_trans $h1 (rweq_symm $h2))

/-- `path_chain h1, h2` applies `rweq_trans h1 h2` for chaining two hypotheses. -/
macro "path_chain" h1:term "," h2:term : tactic =>
  `(tactic| exact rweq_trans $h1 $h2)

/-- `path_chain3 h1, h2, h3` chains three hypotheses via transitivity. -/
macro "path_chain3" h1:term "," h2:term "," h3:term : tactic =>
  `(tactic| exact rweq_trans $h1 (rweq_trans $h2 $h3))

/-- `path_chain4 h1, h2, h3, h4` chains four hypotheses via transitivity. -/
macro "path_chain4" h1:term "," h2:term "," h3:term "," h4:term : tactic =>
  `(tactic| exact rweq_trans $h1 (rweq_trans $h2 (rweq_trans $h3 $h4)))

/-- `path_then_cancel_right` applies congruence then right inverse cancellation.
    Transforms `trans p (trans q (symm q))` to `p`. -/
macro "path_then_cancel_right" : tactic =>
  `(tactic|
    first
    | exact rweq_trans (rweq_trans_congr_right _ (rweq_cmpA_inv_right _)) (rweq_cmpA_refl_right _)
    | apply rweq_trans (rweq_trans_congr_right _ (rweq_cmpA_inv_right _)))

/-- `path_then_cancel_left` applies congruence then left inverse cancellation.
    Transforms `trans (trans (symm q) q) p` to `p`. -/
macro "path_then_cancel_left" : tactic =>
  `(tactic|
    first
    | exact rweq_trans (rweq_trans_congr_left _ (rweq_cmpA_inv_left _)) (rweq_cmpA_refl_left _)
    | apply rweq_trans (rweq_trans_congr_left _ (rweq_cmpA_inv_left _)))

/-! ## Beta/Eta Tactics -/

/-- `path_beta` applies beta reduction rules for products, sigmas, and functions. -/
elab "path_beta" : tactic => Normalizer.run Normalizer.betaRules

/-- `path_eta` applies eta expansion/contraction rules. -/
elab "path_eta" : tactic => Normalizer.run Normalizer.etaRules

/-! ## Calc Support for RwEq -/

/-- Enable calc notation for RwEq: `calc p ≈ q := h₁; _ ≈ r := h₂` -/
@[instance_reducible]
noncomputable def instTransRwEqRwEqRwEq : Trans (α := Path a b) RwEq RwEq RwEq where
  trans := rweq_trans

noncomputable instance : Trans (α := Path a b) RwEq RwEq RwEq := instTransRwEqRwEqRwEq

end Tactic

/-! ## Summary

This module provides comprehensive automation for RwEq reasoning.

### Basic Tactics
1. **path_rfl**: For reflexive cases (p ≈ p)
2. **path_symm**: For applying symmetry (p ≈ q → q ≈ p)
3. **path_simp**: The main workhorse - normalizes with the groupoid and `congrArg` rules
4. **path_simp_all**: Also rewrites with hypotheses
5. **path_decide**: Attempts to close goals automatically

### Transitivity Tactics
6. **path_trans h**: Apply transitivity with hypothesis h
7. **path_trans_via p**: Apply transitivity with explicit intermediate path

### Congruence Tactics
8. **path_congr_left h**: Apply congruence on left of trans
9. **path_congr_right h**: Apply congruence on right of trans
10. **path_congr h1, h2**: Apply congruence on both sides (comma-separated)
11. **path_congr_symm h**: Apply symm congruence (σ(p) ≈ σ(q) from p ≈ q)
12. **path_congrArg f, h**: Apply congrArg congruence (comma-separated)

### Structural Tactics
13. **path_assoc**: Reassociate to the right ((p·q)·r ≈ p·(q·r))
14. **path_assoc_left**: Reassociate to the left
15. **path_unit_left**: Eliminate left unit (refl·p ≈ p)
16. **path_unit_right**: Eliminate right unit (p·refl ≈ p)
17. **path_cancel_left**: Left inverse cancellation (p⁻¹·p ≈ refl)
18. **path_cancel_right**: Right inverse cancellation (p·p⁻¹ ≈ refl)
19. **path_inv_inv**: Double inverse (σ(σ(p)) ≈ p)
20. **path_symm_refl**: Symm of refl (σ(ρ) ≈ ρ)
21. **path_inv_distr**: Distribute symm over trans (σ(p·q) ≈ σ(q)·σ(p))

### Combined Cancellation Tactics
22. **path_then_cancel_right**: Congruence + right inverse cancellation
23. **path_then_cancel_left**: Congruence + left inverse cancellation

### Advanced Automation Tactics
24. **path_auto**: The most powerful tactic - combines simplification,
    congruence, beta/eta rules, and hypothesis search
25. **path_auto!**: Also rewrites with hypotheses

### Normalization Tactics
26. **path_normalize**: Put paths in canonical right-associated form
27. **path_normalize_left**: The same without reassociation

### Beta/Eta Tactics
28. **path_beta**: Apply beta rules for products, sigmas, functions
29. **path_eta**: Apply eta expansion/contraction rules

### Calc Support
The `Trans` instance enables calc notation:
```lean
calc p
  _ ≈ q := h₁
  _ ≈ r := h₂
```

### Implementation Notes

The normalizer uses the lemmas of RwEq.lean for:
- Groupoid laws (unit, associativity, inverses)
- Congruence principles (trans, symm, congrArg, mapLeft, mapRight, map2)
- Beta rules (prod_fst_beta, sigma_fst_beta, fun_app_beta, etc.)
- Eta rules (prod_eta, sigma_eta, fun_eta)

This implements the "Automated path computation via term rewriting"
goal from the computational paths research program.
-/

end Path
end ComputationalPaths
