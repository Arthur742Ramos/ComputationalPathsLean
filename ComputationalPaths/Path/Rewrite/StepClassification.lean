/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.Step
import Lean.Elab.Command

/-!
# Complete Classification of Step Constructors

This module catalogs every constructor of `Step` (the single-step rewrite
relation on computational paths) and classifies it along multiple axes:

  1. **Category**: simplification / reorientation / congruence / distribution /
     type-specific
  2. **Type-former group**: groupoid, Prod, Σ, Sum, Π, transport, context,
     dep-context, bi-context, map, structural
  3. **LHS head constructor**: which `Path` constructor appears at the root of
     the LHS pattern
  4. **Critical-pair potential**: which other rules can overlap the same LHS

`Step` has 77 constructors, and the catalog `allRules` has one entry for each.
The build compares the two lists of names, so they cannot drift apart.

## What is proved and what is not

This file proves facts about the catalog (its numbering, its names and the number
of rules in each category) and gives a few examples of overlapping rules.  The
confluence discussion is an informal analysis.  Confluence and termination are
proved only for the **completed groupoid fragment** on abstract expressions, in
`GroupoidConfluence.lean` (rules 1–8 and 73–77).  Neither is proved for all
77 rules on those expressions.  For `Path.Step` on raw paths both questions are
settled: confluence holds (`ConfluenceProof.hasConfluenceProp`) and termination
fails wherever there is a path (`QuotientPathInduction.step_not_wellFounded`).
Earlier versions of the system had a canonicalization rule, `canon`;
it is not a constructor of `Step`.

## Rule groups

The patterns below are the patterns on expressions.  On `Path` itself `symm`,
`trans` and the type-former operations are functions, not constructors, so a rule
can apply to a path that is not written in the shape of its pattern.

1. **Groupoid rules** (1–8): LHS heads are `symm(refl)`, `symm(symm _)`,
   `trans(refl, _)`, `trans(_, refl)`, `trans(p, symm p)`, `trans(symm p, p)`,
   `symm(trans _ _)`, `trans(trans _ _, _)`.

2. **Product rules** (9–15): LHS heads involve `map2`, `congrArg Prod.fst/snd`,
   `Prod.rec`, `prodMk`, specific to `Prod`.

3. **Sigma rules** (16–19): LHS heads involve `congrArg Sigma.fst`, `sigmaSnd`,
   `sigmaMk`, specific to `Sigma`.

4. **Sum rules** (20–21): LHS heads involve `congrArg (Sum.rec f g)`, specific
   to `Sum`.

5. **Function rules** (22–24): LHS heads involve `congrArg (· a) lamCongr`,
   `lamCongr`, specific to function types.

6. **Dependent application** (25): `apd f (refl a)`.

7. **Transport rules** (26–32): LHS heads involve `stepChain` wrapped around
   transport equalities.

8. **Context rules** (33–48): LHS heads involve `Context.map`, `substLeft`,
   `substRight`.

9. **Dep-context rules** (49–60): LHS heads involve `DepContext.map`,
   `DepContext.substLeft/Right`.

10. **Bi-context / dep-bi-context rules** (61–68): LHS heads involve
    `BiContext.mapLeft/Right/map2`, `DepBiContext.mapLeft/Right/map2`.

11. **Map rules** (69–72): LHS heads involve `Path.mapLeft/Right`.

12. **Structural rules** (73–77): `symm_congr`, `trans_congr_left`,
    `trans_congr_right` propagate steps into subterms, and `trans_cancel_left`,
    `trans_cancel_right` close the critical pairs between `trans_assoc` and the
    inverse laws.

The groups use different labels.  That is no proof that their rules don't
overlap: `prodMk` and `lamCongr` are defined functions, so one path can match
rules from two groups (see the examples after the catalog).

### Critical Pair Categories

A mark ✓ below refers to the groupoid rules, whose critical pairs are proved
joinable in `CriticalPairEnum.lean` (all 48 families, on expressions) and, for
some of them on paths, in `ConfluenceProof.lean`.  The other joins are informal.

#### Category I: Structural Congruence vs. Base Rules

When a rule has LHS `symm(pattern)` or `trans(pattern, _)`, structural
congruence can also apply.  These pairs are:

  - `symm_congr` vs `symm_refl`: LHS `symm(refl)`.
    On expressions `refl` has no redex, so there is no overlap.  For `Path` this
    fails: `trans refl refl` is `refl`, so `trans_refl_left` is a step from
    `refl` to itself.

  - `symm_congr` vs `symm_symm`: LHS `symm(symm p)` where `p` has a redex.
    Left: `symm(symm p) →[symm_congr] symm(symm p')` then `→[symm_symm] p'`.
    Right: `symm(symm p) →[symm_symm] p` then `→ p'`.
    Join: `p'`. ✓

  - `trans_congr_left` vs `trans_refl_left`: LHS `trans(refl, q)`.
    `trans_congr_left` requires a step in the left component, and the expression
    `refl` has no redex, so there is no overlap on expressions.

  - `trans_congr_right` vs `trans_refl_right`: the same for a `refl` on the right.

  - `trans_congr_left` vs `trans_assoc`: LHS `trans(trans(p,q), r)` where
    `trans(p,q)` has a redex (via `trans_congr_left` or `trans_congr_right`).
    Left: apply congruence to get `trans(trans(p',q), r)` or `trans(trans(p,q'), r)`.
    Right: apply `trans_assoc` to get `trans(p, trans(q, r))`.
    Join: apply `trans_assoc` to left result / congruence to right result.
    This is joinable by applying the complementary rule. ✓

#### Category II: Overlapping Groupoid Rules

  - `trans_symm` vs `trans_congr_right` at `trans(p, symm p)`:
    If `p` steps to `p'`, then `symm_congr` gives `trans(p, symm p')` vs `refl`.
    Join: step the left `p` as well, then apply `trans_symm` to
    `trans(p', symm p')`. ✓

  - `trans_assoc` vs `trans_symm`/`symm_trans`:
    Pattern `trans(trans(p, symm(p)), q)`:
    Left: `→[trans_assoc] trans(p, trans(symm(p), q))`.
    Right: `→[trans_congr_left] trans(refl, q) →[trans_refl_left] q`.
    Join from left: `→[trans_cancel_left] q`. ✓
    Without rules 76 and 77 this pair does not join; see
    `NewmanLemma.critical_pair_not_joinable` for a proved instance.

  - `symm_trans_congr` vs `symm_symm`: the two patterns, `symm(trans _ _)` and
    `symm(symm _)`, don't match the same expression at the root.

#### Category III: Congruence vs. Type-Specific Rules

  - `context_congr` vs `context_map_symm`: LHS `symm(C.map p)`.
    Left: `context_congr` propagates step in `p`.
    Right: `context_map_symm` pushes `symm` inside.
    Join: apply the complementary rule to each result (informal).

  - `context_subst_left_beta` vs `context_subst_right_beta`:
    Pattern `trans(r, C.map q)` matches `context_subst_left_beta`.
    Pattern `trans(C.map p, t)` matches `context_subst_right_beta`.
    Both match `trans(C.map p, C.map q)`.  Joinability is not proved here.

### Weight Function for Groupoid Fragment

The groupoid fragment (rules 1–8 + structural congruence 73–75) has a
well-known termination order using the lexicographic pair `(weight, leftWeight)`
defined in `GroupoidTRS.lean`:

  - `weight(refl) = 4`, `weight(symm e) = 2·weight(e) + 1`,
    `weight(trans e₁ e₂) = weight(e₁) + weight(e₂) + 2`
  - Rules 1–7 strictly decrease `weight`.
  - Rule 8 (associativity) preserves `weight` but decreases `leftWeight`.

### Confluence Strategy for the Full System

Only step 1 is proved.  The others are a plan.

1. **Groupoid fragment**: with the two cancellation rules it is terminating and
   confluent, by `cstep_termination` and `confluence` in
   `GroupoidConfluence.lean`.

2. **Type-specific rules** (Prod, Σ, Sum, Π): their overlaps with each other
   and with the groupoid rules are not analysed completely, and joinability of
   those pairs is not proved here.

3. **Context/substitution rules**: More complex.  The substitution rules
   (`substLeft`, `substRight`) create associativity-like critical pairs
   with themselves and with the groupoid `trans_assoc`.  Key critical pairs:
   - `context_subst_left_assoc` vs `context_subst_right_assoc`
   - `context_subst_left_beta` vs `trans_assoc`
   The associativity/cancellation rules (35–48) are meant to handle these.

4. **Transport rules**: these rewrite a `stepChain`.  Their overlaps with the
   other rules are not analysed here.

### Status

- The completed groupoid core is proved terminating and confluent.
- For the 77 patterns read as rules on abstract expressions, termination and
  confluence are open.  The main difficulty is the substitution/context rules.
- For `Path.Step` on raw paths, confluence is proved
  (`ConfluenceProof.hasConfluenceProp`) and termination is false
  (`QuotientPathInduction.step_not_wellFounded`).

## References

- de Queiroz, de Oliveira & Ramos, "Propositional equality, identity types,
  and direct computational paths", SAJL 2016
- Ramos et al., "Explicit Computational Paths", SAJL 2018
-/

namespace ComputationalPaths.Path.Rewrite.StepClassification

/-!
## Complete Constructor Catalog

Each entry: `(RuleNumber, Name, Category, Group, LHS → RHS, CriticalPairsWith)`
-/

/-- Classification categories for Step constructors. -/
inductive RuleCategory where
  /-- Strictly reduces term complexity (e.g., identity laws, cancellation). -/
  | simplification
  /-- Same complexity, different shape (e.g., associativity). -/
  | reorientation
  /-- Applies a rule inside a subterm (e.g., congruence under symm/trans). -/
  | congruence
  /-- Pushes constructors through others (e.g., symm distributing over trans). -/
  | distribution
  /-- Rules specific to Σ, Π, transport, ap, etc. -/
  | typeSpecific
  deriving DecidableEq, Repr

/-- Type-former groups that rules belong to. -/
inductive RuleGroup where
  /-- Basic path algebra: refl, symm, trans. Rules 1–8. -/
  | groupoid
  /-- Product types (Prod). Rules 9–15. -/
  | product
  /-- Dependent pairs (Sigma). Rules 16–19. -/
  | sigma
  /-- Sum types (Sum). Rules 20–21. -/
  | sum
  /-- Function types. Rules 22–24. -/
  | function
  /-- Dependent application. Rule 25. -/
  | depApp
  /-- Transport along paths. Rules 26–32. -/
  | transport
  /-- Unary contexts. Rules 33–48. -/
  | context
  /-- Dependent unary contexts. Rules 49–60. -/
  | depContext
  /-- Binary contexts and dependent binary contexts. Rules 61–68. -/
  | biContext
  /-- mapLeft/mapRight. Rules 69–72. -/
  | mapLR
  /-- Structural congruence and cancellation. Rules 73–77. -/
  | structural
  deriving DecidableEq, Repr

/-- Metadata for a single Step constructor. -/
structure RuleInfo where
  /-- Rule number in the Step definition. -/
  number : Nat
  /-- Constructor name (without `Step.` prefix). -/
  name : String
  /-- Classification category. -/
  category : RuleCategory
  /-- Which type-former group it belongs to. -/
  group : RuleGroup
  /-- Informal description of LHS → RHS. -/
  lhsToRhs : String
  /-- Head constructor of the LHS pattern. -/
  lhsHead : String
  /-- List of rule names this can create critical pairs with. -/
  criticalPairsWith : List String
  deriving Repr

/-- The complete catalog of all 77 Step constructors. -/
def allRules : List RuleInfo := [
  -- ═══════════════════════════════════════════════════════════════
  -- GROUP A: GROUPOID (Basic Path Algebra) — Rules 1–8
  -- ═══════════════════════════════════════════════════════════════
  { number := 1, name := "symm_refl"
  , category := .simplification, group := .groupoid
  , lhsToRhs := "symm(refl a) ▷ refl a"
  , lhsHead := "symm"
  , criticalPairsWith := ["symm_congr", "lam_congr_symm"]
  },
  { number := 2, name := "symm_symm"
  , category := .simplification, group := .groupoid
  , lhsToRhs := "symm(symm p) ▷ p"
  , lhsHead := "symm"
  , criticalPairsWith := ["symm_congr", "symm_refl"]
  },
  { number := 3, name := "trans_refl_left"
  , category := .simplification, group := .groupoid
  , lhsToRhs := "trans(refl a, p) ▷ p"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_congr_left", "trans_congr_right", "trans_assoc"]
  },
  { number := 4, name := "trans_refl_right"
  , category := .simplification, group := .groupoid
  , lhsToRhs := "trans(p, refl b) ▷ p"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_congr_left", "trans_congr_right", "trans_assoc"]
  },
  { number := 5, name := "trans_symm"
  , category := .simplification, group := .groupoid
  , lhsToRhs := "trans(p, symm p) ▷ refl a"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_congr_left", "trans_congr_right", "trans_assoc",
                           "context_subst_right_beta", "context_subst_left_beta"]
  },
  { number := 6, name := "symm_trans"
  , category := .simplification, group := .groupoid
  , lhsToRhs := "trans(symm p, p) ▷ refl b"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_congr_left", "trans_congr_right", "trans_assoc",
                           "context_subst_right_beta", "context_subst_left_beta"]
  },
  { number := 7, name := "symm_trans_congr"
  , category := .distribution, group := .groupoid
  , lhsToRhs := "symm(trans(p, q)) ▷ trans(symm q, symm p)"
  , lhsHead := "symm"
  , criticalPairsWith := ["symm_congr", "symm_symm", "prod_mk_symm"]
  },
  { number := 8, name := "trans_assoc"
  , category := .reorientation, group := .groupoid
  , lhsToRhs := "trans(trans(p, q), r) ▷ trans(p, trans(q, r))"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_congr_left", "trans_congr_right",
                           "trans_refl_left", "trans_refl_right",
                           "trans_symm", "symm_trans",
                           "context_subst_left_beta", "context_subst_right_beta"]
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP B: PRODUCT TYPES (Prod) — Rules 9–15
  -- ═══════════════════════════════════════════════════════════════
  { number := 9, name := "map2_subst"
  , category := .distribution, group := .product
  , lhsToRhs := "map2 f p q ▷ trans(mapRight f a₁ q, mapLeft f p b₂)"
  , lhsHead := "map2"
  , criticalPairsWith := ["prod_fst_beta", "prod_snd_beta", "prod_rec_beta"]
  },
  { number := 10, name := "prod_fst_beta"
  , category := .simplification, group := .product
  , lhsToRhs := "congrArg fst (map2 Prod.mk p q) ▷ p"
  , lhsHead := "congrArg"
  , criticalPairsWith := ["map2_subst"]
  },
  { number := 11, name := "prod_snd_beta"
  , category := .simplification, group := .product
  , lhsToRhs := "congrArg snd (map2 Prod.mk p q) ▷ q"
  , lhsHead := "congrArg"
  , criticalPairsWith := ["map2_subst"]
  },
  { number := 12, name := "prod_rec_beta"
  , category := .simplification, group := .product
  , lhsToRhs := "congrArg (Prod.rec f) (map2 Prod.mk p q) ▷ map2 f p q"
  , lhsHead := "congrArg"
  , criticalPairsWith := ["map2_subst"]
  },
  { number := 13, name := "prod_eta"
  , category := .simplification, group := .product
  , lhsToRhs := "prodMk(fst p, snd p) ▷ p"
  , lhsHead := "prodMk"
  , criticalPairsWith := []
  },
  { number := 14, name := "prod_mk_symm"
  , category := .distribution, group := .product
  , lhsToRhs := "symm(prodMk(p, q)) ▷ prodMk(symm p, symm q)"
  , lhsHead := "symm"
  , criticalPairsWith := ["symm_congr", "symm_trans_congr"]
  },
  { number := 15, name := "prod_map_congrArg"
  , category := .distribution, group := .product
  , lhsToRhs := "congrArg (g×h) (prodMk p q) ▷ prodMk(congrArg g p, congrArg h q)"
  , lhsHead := "congrArg"
  , criticalPairsWith := []
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP C: SIGMA TYPES (Σ) — Rules 16–19
  -- ═══════════════════════════════════════════════════════════════
  { number := 16, name := "sigma_fst_beta"
  , category := .simplification, group := .sigma
  , lhsToRhs := "congrArg Sigma.fst (sigmaMk p q) ▷ stepChain(p.toEq)"
  , lhsHead := "congrArg"
  , criticalPairsWith := []
  },
  { number := 17, name := "sigma_snd_beta"
  , category := .simplification, group := .sigma
  , lhsToRhs := "sigmaSnd(sigmaMk p q) ▷ stepChain(q.toEq)"
  , lhsHead := "sigmaSnd"
  , criticalPairsWith := []
  },
  { number := 18, name := "sigma_eta"
  , category := .simplification, group := .sigma
  , lhsToRhs := "sigmaMk(sigmaFst p, sigmaSnd p) ▷ p"
  , lhsHead := "sigmaMk"
  , criticalPairsWith := []
  },
  { number := 19, name := "sigma_mk_symm"
  , category := .distribution, group := .sigma
  , lhsToRhs := "symm(sigmaMk p q) ▷ sigmaMk(symm p, sigmaSymmSnd ...)"
  , lhsHead := "symm"
  , criticalPairsWith := ["symm_congr"]
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP D: SUM TYPES — Rules 20–21
  -- ═══════════════════════════════════════════════════════════════
  { number := 20, name := "sum_rec_inl_beta"
  , category := .simplification, group := .sum
  , lhsToRhs := "congrArg (Sum.rec f g) (congrArg inl p) ▷ congrArg f p"
  , lhsHead := "congrArg"
  , criticalPairsWith := []
  },
  { number := 21, name := "sum_rec_inr_beta"
  , category := .simplification, group := .sum
  , lhsToRhs := "congrArg (Sum.rec f g) (congrArg inr p) ▷ congrArg g p"
  , lhsHead := "congrArg"
  , criticalPairsWith := []
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP E: FUNCTION TYPES (Π) — Rules 22–24
  -- ═══════════════════════════════════════════════════════════════
  { number := 22, name := "fun_app_beta"
  , category := .simplification, group := .function
  , lhsToRhs := "congrArg (· a) (lamCongr p) ▷ p a"
  , lhsHead := "congrArg"
  , criticalPairsWith := []
  },
  { number := 23, name := "fun_eta"
  , category := .simplification, group := .function
  , lhsToRhs := "lamCongr(fun x => app p x) ▷ p"
  , lhsHead := "lamCongr"
  , criticalPairsWith := []
  },
  { number := 24, name := "lam_congr_symm"
  , category := .distribution, group := .function
  , lhsToRhs := "symm(lamCongr p) ▷ lamCongr(fun x => symm(p x))"
  , lhsHead := "symm"
  , criticalPairsWith := ["symm_congr", "symm_refl"]
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP F: DEPENDENT APPLICATION — Rule 25
  -- ═══════════════════════════════════════════════════════════════
  { number := 25, name := "apd_refl"
  , category := .simplification, group := .depApp
  , lhsToRhs := "apd f (refl a) ▷ refl (f a)"
  , lhsHead := "apd"
  , criticalPairsWith := []
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP G: TRANSPORT — Rules 26–32
  -- ═══════════════════════════════════════════════════════════════
  { number := 26, name := "transport_refl_beta"
  , category := .simplification, group := .transport
  , lhsToRhs := "stepChain(transport_refl ...) ▷ refl x"
  , lhsHead := "stepChain"
  , criticalPairsWith := []
  },
  { number := 27, name := "transport_trans_beta"
  , category := .simplification, group := .transport
  , lhsToRhs := "stepChain(transport_trans ...) ▷ Eq.ndrec ..."
  , lhsHead := "stepChain"
  , criticalPairsWith := []
  },
  { number := 28, name := "transport_symm_left_beta"
  , category := .simplification, group := .transport
  , lhsToRhs := "stepChain(transport_symm_left ...) ▷ Eq.ndrec ..."
  , lhsHead := "stepChain"
  , criticalPairsWith := []
  },
  { number := 29, name := "transport_symm_right_beta"
  , category := .simplification, group := .transport
  , lhsToRhs := "stepChain(transport_symm_right ...) ▷ Eq.ndrec ..."
  , lhsHead := "stepChain"
  , criticalPairsWith := []
  },
  { number := 30, name := "transport_sigmaMk_fst_beta"
  , category := .simplification, group := .transport
  , lhsToRhs := "stepChain(transport_sigmaMk_fst ...) ▷ Eq.ndrec ..."
  , lhsHead := "stepChain"
  , criticalPairsWith := []
  },
  { number := 31, name := "transport_sigmaMk_dep_beta"
  , category := .simplification, group := .transport
  , lhsToRhs := "stepChain(transport_sigmaMk_dep ...) ▷ Eq.ndrec ..."
  , lhsHead := "stepChain"
  , criticalPairsWith := []
  },
  { number := 32, name := "subst_sigmaMk_dep_beta"
  , category := .simplification, group := .transport
  , lhsToRhs := "stepChain(subst_sigmaMk_dep ...) ▷ Eq.ndrec ..."
  , lhsHead := "stepChain"
  , criticalPairsWith := []
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP H: CONTEXT RULES — Rules 33–48
  -- ═══════════════════════════════════════════════════════════════
  { number := 33, name := "context_congr"
  , category := .congruence, group := .context
  , lhsToRhs := "C.map p ▷ C.map q  (given Step p q)"
  , lhsHead := "Context.map"
  , criticalPairsWith := ["context_map_symm", "context_subst_left_beta",
                           "context_subst_right_beta"]
  },
  { number := 34, name := "context_map_symm"
  , category := .distribution, group := .context
  , lhsToRhs := "symm(C.map p) ▷ C.map(symm p)"
  , lhsHead := "symm"
  , criticalPairsWith := ["symm_congr", "context_congr"]
  },
  { number := 35, name := "context_tt_cancel_left"
  , category := .reorientation, group := .context
  , lhsToRhs := "trans(C[p], trans(C[symm p], v)) ▷ trans(C[trans(p, symm p)], v)"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right"]
  },
  { number := 36, name := "context_tt_cancel_right"
  , category := .reorientation, group := .context
  , lhsToRhs := "trans(trans(v, C[p]), C[symm p]) ▷ trans(v, C[trans(p, symm p)])"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right"]
  },
  { number := 37, name := "context_subst_left_beta"
  , category := .simplification, group := .context
  , lhsToRhs := "trans(r, C.map p) ▷ substLeft C r p"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right",
                           "trans_refl_left", "symm_trans", "context_subst_right_beta"]
  },
  { number := 38, name := "context_subst_left_of_right"
  , category := .simplification, group := .context
  , lhsToRhs := "trans(r, substRight C p refl) ▷ substLeft C r p"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right"]
  },
  { number := 39, name := "context_subst_left_assoc"
  , category := .reorientation, group := .context
  , lhsToRhs := "trans(substLeft C r p, t) ▷ trans(r, substRight C p t)"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right"]
  },
  { number := 40, name := "context_subst_right_beta"
  , category := .simplification, group := .context
  , lhsToRhs := "trans(C.map p, t) ▷ substRight C p t"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right",
                           "trans_refl_right", "trans_symm", "context_subst_left_beta"]
  },
  { number := 41, name := "context_subst_right_assoc"
  , category := .reorientation, group := .context
  , lhsToRhs := "trans(substRight C p t, u) ▷ substRight C p (trans(t, u))"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right"]
  },
  { number := 42, name := "context_subst_left_refl_right"
  , category := .simplification, group := .context
  , lhsToRhs := "substLeft C r (refl a) ▷ r"
  , lhsHead := "substLeft"
  , criticalPairsWith := ["context_subst_left_idempotent"]
  },
  { number := 43, name := "context_subst_left_refl_left"
  , category := .simplification, group := .context
  , lhsToRhs := "substLeft C (refl _) p ▷ C.map p"
  , lhsHead := "substLeft"
  , criticalPairsWith := ["context_subst_left_idempotent"]
  },
  { number := 44, name := "context_subst_right_refl_left"
  , category := .simplification, group := .context
  , lhsToRhs := "substRight C (refl a) r ▷ r"
  , lhsHead := "substRight"
  , criticalPairsWith := ["context_subst_right_cancel_inner",
                           "context_subst_right_cancel_outer"]
  },
  { number := 45, name := "context_subst_right_refl_right"
  , category := .simplification, group := .context
  , lhsToRhs := "substRight C p (refl _) ▷ C.map p"
  , lhsHead := "substRight"
  , criticalPairsWith := ["context_subst_right_cancel_inner",
                           "context_subst_right_cancel_outer"]
  },
  { number := 46, name := "context_subst_left_idempotent"
  , category := .simplification, group := .context
  , lhsToRhs := "substLeft C (substLeft C r refl) p ▷ substLeft C r p"
  , lhsHead := "substLeft"
  , criticalPairsWith := ["context_subst_left_refl_right"]
  },
  { number := 47, name := "context_subst_right_cancel_inner"
  , category := .simplification, group := .context
  , lhsToRhs := "substRight C p (substRight C refl t) ▷ substRight C p t"
  , lhsHead := "substRight"
  , criticalPairsWith := ["context_subst_right_refl_left"]
  },
  { number := 48, name := "context_subst_right_cancel_outer"
  , category := .simplification, group := .context
  , lhsToRhs := "substRight C refl (substRight C p t) ▷ substRight C p t"
  , lhsHead := "substRight"
  , criticalPairsWith := ["context_subst_right_refl_left"]
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP I: DEPENDENT CONTEXT RULES — Rules 49–60
  -- ═══════════════════════════════════════════════════════════════
  { number := 49, name := "depContext_congr"
  , category := .congruence, group := .depContext
  , lhsToRhs := "DC.map p ▷ DC.map q  (given Step p q)"
  , lhsHead := "DepContext.map"
  , criticalPairsWith := ["depContext_map_symm", "depContext_subst_left_beta",
                           "depContext_subst_right_beta"]
  },
  { number := 50, name := "depContext_map_symm"
  , category := .distribution, group := .depContext
  , lhsToRhs := "symm(DC.map p) ▷ DC.symmMap p"
  , lhsHead := "symm"
  , criticalPairsWith := ["symm_congr", "depContext_congr"]
  },
  { number := 51, name := "depContext_subst_left_beta"
  , category := .simplification, group := .depContext
  , lhsToRhs := "trans(transport_ctx r, DC.map p) ▷ DC.substLeft r p"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right"]
  },
  { number := 52, name := "depContext_subst_left_assoc"
  , category := .reorientation, group := .depContext
  , lhsToRhs := "trans(DC.substLeft r p, t) ▷ trans(transport_ctx r, DC.substRight p t)"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right"]
  },
  { number := 53, name := "depContext_subst_right_beta"
  , category := .simplification, group := .depContext
  , lhsToRhs := "trans(DC.map p, t) ▷ DC.substRight p t"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right"]
  },
  { number := 54, name := "depContext_subst_right_assoc"
  , category := .reorientation, group := .depContext
  , lhsToRhs := "trans(DC.substRight p t, u) ▷ DC.substRight p (trans(t, u))"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_assoc", "trans_congr_left", "trans_congr_right"]
  },
  { number := 55, name := "depContext_subst_left_refl_right"
  , category := .simplification, group := .depContext
  , lhsToRhs := "DC.substLeft r (refl a) ▷ r"
  , lhsHead := "DepContext.substLeft"
  , criticalPairsWith := ["depContext_subst_left_idempotent"]
  },
  { number := 56, name := "depContext_subst_left_refl_left"
  , category := .simplification, group := .depContext
  , lhsToRhs := "DC.substLeft (refl _) p ▷ DC.map p"
  , lhsHead := "DepContext.substLeft"
  , criticalPairsWith := ["depContext_subst_left_idempotent"]
  },
  { number := 57, name := "depContext_subst_right_refl_left"
  , category := .simplification, group := .depContext
  , lhsToRhs := "DC.substRight (refl a) r ▷ r"
  , lhsHead := "DepContext.substRight"
  , criticalPairsWith := ["depContext_subst_right_cancel_inner"]
  },
  { number := 58, name := "depContext_subst_right_refl_right"
  , category := .simplification, group := .depContext
  , lhsToRhs := "DC.substRight p (refl _) ▷ DC.map p"
  , lhsHead := "DepContext.substRight"
  , criticalPairsWith := ["depContext_subst_right_cancel_inner"]
  },
  { number := 59, name := "depContext_subst_left_idempotent"
  , category := .simplification, group := .depContext
  , lhsToRhs := "DC.substLeft (DC.substLeft r refl) p ▷ DC.substLeft r p"
  , lhsHead := "DepContext.substLeft"
  , criticalPairsWith := ["depContext_subst_left_refl_right"]
  },
  { number := 60, name := "depContext_subst_right_cancel_inner"
  , category := .simplification, group := .depContext
  , lhsToRhs := "DC.substRight p (DC.substRight refl t) ▷ DC.substRight p t"
  , lhsHead := "DepContext.substRight"
  , criticalPairsWith := ["depContext_subst_right_refl_left"]
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP J: BI-CONTEXT / DEP-BI-CONTEXT — Rules 61–68
  -- ═══════════════════════════════════════════════════════════════
  { number := 61, name := "depBiContext_mapLeft_congr"
  , category := .congruence, group := .biContext
  , lhsToRhs := "DBC.mapLeft p b ▷ DBC.mapLeft q b  (given Step p q)"
  , lhsHead := "DepBiContext.mapLeft"
  , criticalPairsWith := []
  },
  { number := 62, name := "depBiContext_mapRight_congr"
  , category := .congruence, group := .biContext
  , lhsToRhs := "DBC.mapRight a p ▷ DBC.mapRight a q  (given Step p q)"
  , lhsHead := "DepBiContext.mapRight"
  , criticalPairsWith := []
  },
  { number := 63, name := "depBiContext_map2_congr_left"
  , category := .congruence, group := .biContext
  , lhsToRhs := "DBC.map2 p r ▷ DBC.map2 q r  (given Step p q)"
  , lhsHead := "DepBiContext.map2"
  , criticalPairsWith := ["depBiContext_map2_congr_right"]
  },
  { number := 64, name := "depBiContext_map2_congr_right"
  , category := .congruence, group := .biContext
  , lhsToRhs := "DBC.map2 p q ▷ DBC.map2 p r  (given Step q r)"
  , lhsHead := "DepBiContext.map2"
  , criticalPairsWith := ["depBiContext_map2_congr_left"]
  },
  { number := 65, name := "biContext_mapLeft_congr"
  , category := .congruence, group := .biContext
  , lhsToRhs := "BC.mapLeft p b ▷ BC.mapLeft q b  (given Step p q)"
  , lhsHead := "BiContext.mapLeft"
  , criticalPairsWith := []
  },
  { number := 66, name := "biContext_mapRight_congr"
  , category := .congruence, group := .biContext
  , lhsToRhs := "BC.mapRight a p ▷ BC.mapRight a q  (given Step p q)"
  , lhsHead := "BiContext.mapRight"
  , criticalPairsWith := []
  },
  { number := 67, name := "biContext_map2_congr_left"
  , category := .congruence, group := .biContext
  , lhsToRhs := "BC.map2 p r ▷ BC.map2 q r  (given Step p q)"
  , lhsHead := "BiContext.map2"
  , criticalPairsWith := ["biContext_map2_congr_right"]
  },
  { number := 68, name := "biContext_map2_congr_right"
  , category := .congruence, group := .biContext
  , lhsToRhs := "BC.map2 p q ▷ BC.map2 p r  (given Step q r)"
  , lhsHead := "BiContext.map2"
  , criticalPairsWith := ["biContext_map2_congr_left"]
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP K: MAP LEFT/RIGHT — Rules 69–72
  -- ═══════════════════════════════════════════════════════════════
  { number := 69, name := "mapLeft_congr"
  , category := .congruence, group := .mapLR
  , lhsToRhs := "mapLeft f p b ▷ mapLeft f q b  (given Step p q)"
  , lhsHead := "mapLeft"
  , criticalPairsWith := ["mapLeft_ofEq"]
  },
  { number := 70, name := "mapRight_congr"
  , category := .congruence, group := .mapLR
  , lhsToRhs := "mapRight f a p ▷ mapRight f a q  (given Step p q)"
  , lhsHead := "mapRight"
  , criticalPairsWith := ["mapRight_ofEq"]
  },
  { number := 71, name := "mapLeft_ofEq"
  , category := .simplification, group := .mapLR
  , lhsToRhs := "mapLeft f (stepChain h) b ▷ stepChain(congrArg (· b) h)"
  , lhsHead := "mapLeft"
  , criticalPairsWith := ["mapLeft_congr"]
  },
  { number := 72, name := "mapRight_ofEq"
  , category := .simplification, group := .mapLR
  , lhsToRhs := "mapRight f a (stepChain h) ▷ stepChain(congrArg (f a) h)"
  , lhsHead := "mapRight"
  , criticalPairsWith := ["mapRight_congr"]
  },

  -- ═══════════════════════════════════════════════════════════════
  -- GROUP L: STRUCTURAL CONGRUENCE AND CANCELLATION — Rules 73–77
  -- ═══════════════════════════════════════════════════════════════
  { number := 73, name := "symm_congr"
  , category := .congruence, group := .structural
  , lhsToRhs := "symm p ▷ symm q  (given Step p q)"
  , lhsHead := "symm"
  , criticalPairsWith := ["symm_refl", "symm_symm", "symm_trans_congr",
                           "prod_mk_symm", "sigma_mk_symm", "lam_congr_symm",
                           "context_map_symm", "depContext_map_symm"]
  },
  { number := 74, name := "trans_congr_left"
  , category := .congruence, group := .structural
  , lhsToRhs := "trans(p, r) ▷ trans(q, r)  (given Step p q)"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_refl_left", "trans_refl_right", "trans_symm",
                           "symm_trans", "trans_assoc",
                           "context_subst_left_beta", "context_subst_right_beta",
                           "context_tt_cancel_left", "context_tt_cancel_right",
                           "context_subst_left_assoc", "context_subst_right_assoc",
                           "depContext_subst_left_beta", "depContext_subst_right_beta",
                           "depContext_subst_left_assoc", "depContext_subst_right_assoc",
                           "trans_congr_right"]
  },
  { number := 75, name := "trans_congr_right"
  , category := .congruence, group := .structural
  , lhsToRhs := "trans(p, q) ▷ trans(p, r)  (given Step q r)"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_refl_left", "trans_refl_right", "trans_symm",
                           "symm_trans", "trans_assoc",
                           "context_subst_left_beta", "context_subst_right_beta",
                           "context_tt_cancel_left", "context_tt_cancel_right",
                           "context_subst_left_assoc", "context_subst_right_assoc",
                           "depContext_subst_left_beta", "depContext_subst_right_beta",
                           "depContext_subst_left_assoc", "depContext_subst_right_assoc",
                           "trans_congr_left"]
  },
  { number := 76, name := "trans_cancel_left"
  , category := .simplification, group := .structural
  , lhsToRhs := "trans(p, trans(symm p, q)) ▷ q"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_congr_left", "trans_congr_right",
                           "trans_refl_left", "trans_refl_right",
                           "trans_symm", "symm_trans", "trans_assoc",
                           "trans_cancel_right"]
  },
  { number := 77, name := "trans_cancel_right"
  , category := .simplification, group := .structural
  , lhsToRhs := "trans(symm p, trans(p, q)) ▷ q"
  , lhsHead := "trans"
  , criticalPairsWith := ["trans_congr_left", "trans_congr_right",
                           "trans_refl_left", "trans_refl_right",
                           "trans_symm", "symm_trans", "trans_assoc",
                           "trans_cancel_left"]
  }
]

/-- The rules are numbered 1 to 77 in order. -/
theorem allRules_numbers :
    allRules.map (·.number) = (List.range 77).map (· + 1) := by
  decide

open Lean Elab Command in
/- The catalog lists exactly the constructors of `Step`, in declaration order.
If a constructor is added, removed or renamed, this stops the build. -/
run_cmd do
  let info ← liftCoreM <| getConstInfoInduct ``ComputationalPaths.Path.Step
  let ctors := info.ctors.map fun n => n.getString!
  unless allRules.map (·.name) == ctors do
    throwError "`allRules` does not match the constructors of `Step`"

/-!
## Summary Statistics
-/

/-- Total number of constructors. -/
def totalRules : Nat := allRules.length

/-- `Step` has 77 constructors. -/
theorem totalRules_eq : totalRules = 77 := rfl

/-- Rules by category. -/
def simplificationRules : List RuleInfo :=
  allRules.filter (·.category == .simplification)

def reorientationRules : List RuleInfo :=
  allRules.filter (·.category == .reorientation)

def congruenceRules : List RuleInfo :=
  allRules.filter (·.category == .congruence)

def distributionRules : List RuleInfo :=
  allRules.filter (·.category == .distribution)

/-- The rules that are classified as type-specific.  There are none: the type-former
rules are classified by what they do, and `RuleInfo.group` records the type former. -/
def typeSpecificRules : List RuleInfo :=
  allRules.filter (·.category == .typeSpecific)

theorem simplificationRules_length : simplificationRules.length = 47 := by decide

theorem reorientationRules_length : reorientationRules.length = 7 := by decide

theorem congruenceRules_length : congruenceRules.length = 15 := by decide

theorem distributionRules_length : distributionRules.length = 8 := by decide

theorem typeSpecificRules_length : typeSpecificRules.length = 0 := by decide

/-- The five categories have 77 rules together. -/
theorem category_counts_sum :
    simplificationRules.length + reorientationRules.length + congruenceRules.length +
      distributionRules.length + typeSpecificRules.length = totalRules := by
  decide

/-!
## Overlapping rules

Each pair of examples below gives two steps from the same path.
-/

noncomputable section Overlaps

universe u

variable {A B : Type u}

-- `prodMk p q` is a `trans`, so `symm (prodMk p q)` matches `prod_mk_symm` and
-- `symm_trans_congr`.
example {a₁ a₂ : A} {b₁ b₂ : B} (p : Path a₁ a₂) (q : Path b₁ b₂) :
    Path.Step (Path.symm (Path.prodMk p q)) (Path.prodMk (Path.symm p) (Path.symm q)) :=
  .prod_mk_symm p q

example {a₁ a₂ : A} {b₁ b₂ : B} (p : Path a₁ a₂) (q : Path b₁ b₂) :
    Path.Step (Path.symm (Path.prodMk p q))
      (Path.trans (Path.symm (Path.mapRight Prod.mk a₂ q))
        (Path.symm (Path.mapLeft Prod.mk p b₁))) :=
  .symm_trans_congr (Path.mapLeft Prod.mk p b₁) (Path.mapRight Prod.mk a₂ q)

-- `lamCongr` of reflexivities is reflexivity, so its `symm` matches `lam_congr_symm`
-- and `symm_refl`.
example (f : A → B) :
    Path.Step (Path.symm (Path.lamCongr (fun x => Path.refl (f x))))
      (Path.lamCongr (fun x => Path.symm (Path.refl (f x)))) :=
  .lam_congr_symm _

example (f : A → B) :
    Path.Step (Path.symm (Path.lamCongr (fun x => Path.refl (f x)))) (Path.refl f) :=
  .symm_refl f

-- `trans refl refl` is `refl`, so `refl` is not a normal form for `Path.Step`.
example (a : A) : Path.Step (Path.refl a) (Path.refl a) :=
  .trans_refl_left (Path.refl a)

end Overlaps

/-!
## Critical Pairs Requiring Joinability Proofs

In TIERs 1 and 2 the marks ✓ refer to proofs elsewhere.  `CriticalPairEnum.lean`
has all 48 critical-pair families of the completed groupoid rules on expressions,
with a join for each, and `ConfluenceProof.lean` has joins for paths
(`local_confluence_tt_rrr` and the lemmas beside it).  The joins in the later
tiers are informal.

### TIER 1: Groupoid × Groupoid

These are the classic word-problem critical pairs for free groupoids:

1. `trans_assoc` vs `trans_refl_left`:
   `trans(trans(refl, q), r)` → `trans(q, r)` vs `trans(refl, trans(q, r))`
   Join: `trans(q, r)` via `trans_refl_left` on the right. ✓

2. `trans_assoc` vs `trans_refl_right`:
   `trans(trans(p, refl), r)` → `trans(p, r)` vs `trans(p, trans(refl, r))`
   Join: `trans(p, r)` via `trans_refl_left` on right side. ✓

3. `trans_assoc` vs `trans_symm`:
   `trans(trans(p, symm(p)), r)` → `trans(refl, r)` → `r`
   vs `trans(p, trans(symm(p), r))` → `r` by `trans_cancel_left`. ✓

4. `trans_assoc` vs `symm_trans`:
   `trans(trans(symm(p), p), r)` → `trans(refl, r)` → `r`
   vs `trans(symm(p), trans(p, r))`. ✓

5. `trans_assoc` vs `trans_assoc` (self-overlap):
   `trans(trans(trans(p,q), r), s)`:
   Left: `trans(trans(p,q), trans(r,s))` then `trans(p, trans(q, trans(r,s)))`.
   Right: `trans(trans(p, trans(q,r)), s)` then `trans(p, trans(trans(q,r), s))`
          then `trans(p, trans(q, trans(r,s)))`.
   Join: same. ✓

### TIER 2: Structural Congruence × Base Rules

6. `symm_congr` vs `symm_refl` at `symm(refl)`:
   `symm_congr` requires a step inside `refl`.  The expression `refl` is a normal
   form, so there is no critical pair on expressions.  (On `Path`, `refl` steps to
   itself; see the last example above.)

7. `symm_congr` vs `symm_symm` at `symm(symm p)`:
   If `symm p →[symm_congr via step in p] symm p'`:
   Left: `symm(symm p) →[symm_congr] symm(symm p')` →[symm_symm] `p'`.
   Right: `symm(symm p) →[symm_symm] p` → `p'`.
   Join: `p'`. ✓

8. `symm_congr` vs `symm_trans_congr` at `symm(trans(p,q))`:
   Left: `symm(trans(p,q)) →[symm_congr via step in trans(p,q)]
          symm(trans(p',q))` or `symm(trans(p,q'))`.
   Right: `symm(trans(p,q)) →[symm_trans_congr] trans(symm(q), symm(p))`.
   Join requires showing `symm(trans(p',q))` and `trans(symm(q), symm(p'))`
   are joinable — apply `symm_trans_congr` to left, `symm_congr/trans_congr`
   to right. ✓

9. `trans_congr_left` vs `trans_congr_right` at `trans(p,q)`:
   Both apply when `p` and `q` have independent redexes.
   Left: `trans(p', q)`. Right: `trans(p, q')`.
   Join: `trans(p', q')` by applying the complementary congruence. ✓

10. `trans_congr_left` vs `trans_assoc` at `trans(trans(p,q), r)`:
    Left: step inside `trans(p,q)` gives `trans(trans(p',q), r)` or
          `trans(trans(p,q'), r)`.
    Right: `trans(p, trans(q,r))`.
    Join: apply `trans_assoc` to left / congruence to right. ✓

### TIER 3: Structural Congruence × Distribution Rules

11. `symm_congr` vs `prod_mk_symm` at `symm(prodMk(p,q))`:
    Left: step inside `prodMk(p,q)`.
    Right: `prodMk(symm(p), symm(q))`.
    Join: apply distribution rule to left / congruence to right (informal).

12. `symm_congr` vs `sigma_mk_symm` at `symm(sigmaMk(p,q))`:
    Same pattern (informal).

13. `symm_congr` vs `lam_congr_symm` at `symm(lamCongr p)`:
    Same pattern (informal).

14. `symm_congr` vs `context_map_symm` at `symm(C.map p)`:
    Same pattern (informal).

15. `symm_congr` vs `depContext_map_symm` at `symm(DC.map p)`:
    Same pattern (informal).

### TIER 4: Context × Groupoid

16. `context_subst_left_beta` vs `trans_assoc`:
    `trans(trans(r', C.map p), s)`:
    Left (assoc): `trans(r', trans(C.map p, s))` → `trans(r', substRight C p s)`.
    Right (subst_left on inner): need `trans(r', ...)` to line up.
    Join via `context_subst_left_assoc` (informal).

17. `context_subst_right_beta` vs `trans_assoc`:
    Similar, joins via `context_subst_right_assoc` (informal).

### TIER 5: Map × Structural

18. `mapLeft_congr` vs `mapLeft_ofEq`:
    If `p = stepChain h` and `p` steps to `q`:
    Left: `mapLeft f q b`. Right: `stepChain(congrArg (· b) h)`.
    This is joinable if `q` also eventually reduces to a `stepChain`, which is
    not proved here.

### SUMMARY

- The completed groupoid fragment is proved terminating and confluent
  (`GroupoidConfluence.lean`).
- The joins of TIERs 3 to 5 are informal.
- For the 77 patterns read as rules on abstract expressions, termination and
  confluence are open, including the context/substitution rules.  On raw paths
  `Path.Step` is confluent (`ConfluenceProof.hasConfluenceProp`) and does not
  terminate (`QuotientPathInduction.step_not_wellFounded`).

SUGGESTED APPROACH: Layered/modular confluence proof:
  Layer 0: Groupoid (rules 1–8, 73–77) — proved, in GroupoidConfluence.lean.
  Layer 1: Type-specific β/η (rules 9–25).
  Layer 2: Transport (rules 26–32) — one-way simplifications with unique
           `stepChain` targets.
  Layer 3: Context/substitution (rules 33–60) — the hardest layer. Need to
           show all substitution critical pairs join.
  Layer 4: Bi-context/map congruences (rules 61–72) — pure congruence
           propagation.

Layers 1 to 4 remain to be done.
-/

end ComputationalPaths.Path.Rewrite.StepClassification
