# Errata and corrections

This file records corrections to earlier public descriptions of this
development. No theorem that the article or the book cites is retracted; what
changes is naming and interpretation.

It has two parts: the article arXiv:2511.19142, (C1) to (C5), and the companion
book, by page.

The corrections to the article are stated in full, with proofs, in
`paper/adequacy/main.tex` (*Identity Elimination with Observable Metadata, and
the Collapse of a Computational-Path Rewrite Quotient*), Section
"Which earlier statements are corrected".

## Affected artifacts

| Artifact | Status |
| --- | --- |
| arXiv:2511.19142, *Formalizing Computational Paths and Fundamental Groups in Lean* | Corrected below; a revised version is to be posted alongside the adequacy articles |
| *Computational Paths: The Calculus of Equality* (College Publications, 2026) | Corrected [below, by page](#companion-book) |
| Repository `README.md` and module documentation | Updated |
| `paper/main.tex` (monograph/preprint source) | Updated |

## (C1) The `π₁` aliases

Two names in the development, and the accompanying documentation, presented the
**winding-expression quotients** as fundamental groups of the circle and the
torus computed by the computational-path machinery.

The encode/decode theorems behind `circlePiOneEquivInt` and
`torusPiOneEquivIntProd` are correct, but they are theorems about a separately
introduced syntax of loop expressions. They are **not** statements about
`PathRwQuot`, and they cannot be transported to it
(`MetadataRepair.no_circle_genuine_synthetic_bridge` and its torus analogue).

These objects are now named as *synthetic winding presentations*. The phrase
"genuine fundamental group" is replaced by "genuine `PathRwQuot` loop
quotient".

## (C2) The "drop-in replacement" description

The abstract of arXiv:2511.19142 describes the trace-carrying `Path` record as a
drop-in replacement for propositional equality, and presents the circle and
torus results without the genuine/synthetic distinction. Both descriptions are
withdrawn.

- The raw record is **not** interchangeable with ambient equality: its
  reflexivity fiber is `List A`, so it admits no unrestricted based eliminator
  on any pointed carrier (`MetadataRepair.raw_loop_fiber_not_contractible`).
- Its rewrite quotient **is** interchangeable with ambient equality, but only in
  the degenerate sense that `PathRwQuot A a b ≃ PLift (a = b)` for every carrier
  (`QuotientPathInduction.rweq_total`,
  `QuotientPathInduction.pathRwQuotEquivPLiftEq`). It therefore retains no
  computational-path information, and every invariant on it is constant.

## (C3) The suggested genuine/synthetic bridge

A connection between the genuine and synthetic objects was described as
unformalized future work. It is not future work: no equivalence exists under the
current definitions, and by the collapse theorem no change of carrier can
produce one
(`QuotientPathInduction.no_loop_quotient_equiv_of_not_contractible`).

## (C4) Normalization as a characterization of `RwEq`

Some documentation described the implemented normalization function as
characterizing rewrite equivalence. That function depends only on the ambient
equality, so it is a **sound invariant** of `RwEq`; equality of normal forms is
not by itself a rewrite certificate. A converse requires a separately supplied
complete step system.

## (C5) Unqualified "path induction" claims

`PathRwQuot` does support unrestricted based path induction on every carrier,
with a beta law that is here even judgmental. Stated without its cause, this
invites the reading that a proof-relevant path object has been shown to admit
`J`. It has not. The supported formulation keeps the reason attached:

> the implemented rewrite quotient supports path induction **because** it is
> equivalent to ambient equality.

## Axiom footprint

The results named in (C1) to (C5) depend only on `propext` and `Quot.sound`.
`Classical.choice` is not used, and the development declares no custom axioms.

## Companion book

*Computational Paths: The Calculus of Equality* (College Publications, 2026).
Page numbers are those of the preprint of March 23, 2026. The printed edition may
differ.

Many of the entries come from one fact. The book uses the word "path" for two
objects:

- a **raw path** `Path a b`, a list of steps with a proof of `a = b`. Any two
  parallel raw paths are related by `RwEq` (`QuotientPathInduction.rweq_total`).
- a **path expression**, a term of a syntax with its own rewrite relation, such
  as `GroupoidTRS.Expr` or `Presented.RawPath`. Here rewriting can tell
  expressions apart.

Results on normal forms, free groups and nontrivial fundamental groups concern
expressions. They do not carry over to raw paths.

| Pages | Subject | Correction |
| --- | --- | --- |
| 16, 128, 130–132, 137–155, 525 | Termination and confluence of the 77 rules | [(B1)](#b1-termination-and-confluence-pp-16-128-130132-137155-and-525) |
| 18, 386 | Contractible based path space | [(B2)](#b2-the-based-path-space-pp-18-and-386) |
| 17, 18, 267, 287, 505, 519–521 | Which levels of the tower are contractible | [(B3)](#b3-the-levels-of-the-tower-pp-17-18-267-287-505-and-519521) |
| 366–382 | Fundamental groups of the circle and the torus | [(B4)](#b4-the-circle-and-the-torus-pp-366382) |
| 378, 382 | Seifert–van Kampen and the figure-eight | [(B5)](#b5-seifertvan-kampen-and-the-figure-eight-pp-378-and-382) |
| 408, 425, 434 | Names that promise more than they say | [(B6)](#b6-names-pp-408-425-and-434) |

### (B1) Termination and confluence (pp. 16, 128, 130–132, 137–155 and 525)

Theorems 1.17, 5.6, 5.19, 5.21, 5.26 and 5.33 state termination, confluence and
decidability for all 77 rules. Lean proves them only for the **completed groupoid
fragment** on expressions: the eight groupoid rules and the two cancellation
rules, closed under congruence (`GroupoidConfluence.cstep_termination`,
`GroupoidConfluence.confluence`). For the 77 rules on a suitable syntax, both
properties are open.

**The printed measure does not work.** Definition 5.1 (p. 137) charges 4 for every
node. Rule 7, `symm (trans p q) → trans (symm q) (symm p)`, takes the weight from
`w(p) + w(q) + 8` to `w(p) + w(q) + 12`, so the weight **rises by 4**.

- Page 139 says that Rule 7 increases the weight "locally". The proof of Theorem
  5.6 on the same page needs every step to decrease the measure.
- Page 137 says that base weight 4 makes every rule decreasing. No other base
  weight does either: with cost `c` for each node, Rule 7 adds `c`
  (`GroupoidTRS.Expr.uniformWeight_symm_trans`).
- The weight of Definition 4.44 (p. 130) charges 1 for each composition and
  inverse, so it rises by 1.
- Lean uses `w(symm p) = 2 w(p) + 1` and `w(trans p q) = w(p) + w(q) + 2`, with
  weight 4 for `refl` and for atoms. Rules 1 to 7 decrease this weight. Rule 8
  keeps it and decreases the left weight (`GroupoidTRS.Expr.step_lex_decrease`).

The bound of Proposition 5.36 (p. 151) rests on the printed measure, so its proof
does not stand.

**Rules 1 to 8 alone are not confluent.** Local confluence needs the two
cancellation rules `p · (p⁻¹ · q) → q` and `p⁻¹ · (p · q) → q`
(`GroupoidTRS.step_not_locally_confluent`).

**On raw paths termination is false.** Unit rewriting computes: `trans (refl a) p`
reduces to `p` itself, so every raw path has a step to itself
(`QuotientPathInduction.stepSelf`, `step_not_wellFounded`), and no raw path is a
normal form for `Step` (`no_step_normal_form`). Theorem 1.17(a), Theorem 4.40
(p. 128) and Remark 4.47 (pp. 130–131) should be read for expressions. The
equivalence `p ∼ q ⟺ nf p = nf q` is still true of raw paths, because both sides
always hold. For the same reason the decision problem of Theorem 4.50 (p. 132) is
trivial there: the answer is always yes.

Theorem 5.40 (p. 153) identifies loops up to rewriting with a free group. This is
a result about expressions with atoms. The quotient of raw loops is trivial
(`PiOne.eq_id`).

The table on p. 525 gives `Path/Rewrite/Confluence.lean` for confluence. That file
derives Church–Rosser from a confluence hypothesis. The unconditional theorem is in
`Path/Rewrite/GroupoidConfluence.lean`, for the fragment above. For the interchange
law the table gives `Path/DoubleCategoryPaths.lean`, where squares are propositions
and the law holds for any two composites. The construction on 2-cells is
`Coherence.Interchange.interchange`.

### (B2) The based path space (pp. 18 and 386)

Theorem 1.21 (p. 18) and the proof of Proposition 14.4 (p. 386) call
`Σ (b : A), Path a b` contractible. The book's own Theorem 11.21 (pp. 315–316) says
that the **syntactic** based path space is not contractible, and Lean proves this in
`HoTT.JForPath.bps_not_contractible`. What is contractible is the **semantic**
space, built on equality (`HoTT.JDerivation.contraction`). The `J` eliminator is
derived from the semantic one. Remark 11.11 (p. 313) makes the same distinction.

### (B3) The levels of the tower (pp. 17, 18, 267, 287, 505 and 519–521)

**Level 2 is contractible.** Pages 519 and 520 say that parallel paths without a
connecting rewrite sequence have no derivation between them, and that `loop` and
`loop · loop` on the circle are such a pair. This is wrong for the `Path` and
`Derivation₂` of the library. `OmegaGroupoid.contractibility₂` gives a derivation
between any two parallel raw paths. Proposition 4.29 (p. 124) already implies it,
since `toEq` takes values in a proposition. The statement on p. 267 that 2-cells
"are not declared contractible" is true of the presentation, but they are
contractible, so this does not preserve a nontrivial `π₁`.

The explanation "This is why `π₁(S¹) = ℤ`" (p. 520) is therefore also wrong. The
integers come from a presented circle; see (B4).

**Levels 3 and up are filled by constructors.** Pages 287 and 521 call dimensions 1
to 3 "genuinely non-trivial"; pages 17 and 505 say much the same. In Lean:

| Level | Contracted by | Rests on |
| --- | --- | --- |
| 2 | `contractibility₂` | the theorem `rweqAny` |
| 3 | `contractibility₃` | the constructor `MetaStep₃.rweq_transport`, which connects any two parallel 2-cells |
| 4 | `contractibility₄` | the constructor `MetaStep₄.diamond_filler` |
| 5 | `contractibilityHigh` | the constructor `MetaStepHigh.diamond_filler` |

This tower stops at level 5: the number in `DerivationHigh n` is an unused label
(`DerivationHigh.relabel_relabel`). The tower in all dimensions is
`OmegaFoundations.NativeTower`, where every level above 2 has one cell for each
parallel pair.

`contractibility₃` first tries structural normalization and uses `rweq_transport`
when that does not finish. So level 3 is contractible too, by construction and not
from the other coherence cells alone. What is left at levels 2 and 3 is that
parallel cells can be **different terms**: for example, the two ends of the
interchange cell are different 2-cells (`Coherence.Interchange.whisker_orders_ne`).

The same applies to Theorem 1.20 (p. 18): the Eckmann–Hilton 3-cell in Lean uses
`contractibility₃`, so it is not built only from the rewrite rules. The algebraic
argument is `EckmannHilton.TwoOperations.mul_comm`.

Pages 287 and 519 to 521 also report a constructive polygraph with ten families of
2-cells, nine of 3-cells and acyclicity above dimension 3. Lean proves convergence
of the completed groupoid system
(`completed_groupoid_trs_convergent`, formerly `acyclic_above_3`). That the nine
families generate all 3-cells, and that no 4-cells are needed, is open.

### (B4) The circle and the torus (pp. 366–382)

`circlePiOneEquivInt` (Formalization 13.13, pp. 366–367) and
`torusPiOneEquivIntProdSimple` (Formalization 13.18, pp. 369–370) are correct
theorems about **separately presented loop expressions**, related when their winding
numbers agree. They are not about the full rewrite quotient of `Circle` or
`Circle × Circle`, which is trivial (`PiOne.eq_id`, `PiOne.not_equiv_int`). This is
(C1) for the book. The table on p. 380 and the notes on pp. 381–382 need the same
reading: every group in the table is the group of a presentation.

The versions that match Definitions 13.7 and 13.14, where the relations are the
groupoid laws and the stated relators, are:

- circle, one generator and no relators:
  `CirclePresented.OneGenerator.piOneGroupEquivInt`
- torus, generators `a`, `b` with `ab = ba`: `TorusPresented.piOneGroupEquivIntProd`

### (B5) Seifert–van Kampen and the figure-eight (pp. 378 and 382)

- `Pushout.pi1_equiv_amalg` (p. 378) does not exist in the library.
- `seifertVanKampenEquiv`, the theorem of the file cited on p. 382, assumes
  `HasPushoutSVKEncodeDecode`. No instance exists for all pushouts
  (`AmalgamationOnlyObstruction.hasPushoutSVKEncodeDecode_impossible`).
- `figureEightPiOneEquivFreeGroup` (p. 378) assumes `HasWedgeSVKDecodeBijective`
  for two circles. This assumption is **false**, for the circle and for any two
  pointed types (`AmalgamationOnlyObstruction.hasWedgeSVKDecodeBijective_impossible`):
  the empty word and the word with one identity letter decode to the same class. The
  equivalence is therefore vacuous, and it does not establish `π₁ ≅ F₂`.

The theorems to cite, without such assumptions, are
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv` and
`PresentedSeifertVanKampen.figureEightPresentedPiOneEquiv`. The presented
figure-eight group is not commutative (`figureEightPresented_noncommutative`).

### (B6) Names (pp. 408, 425 and 434)

- `HasFDT`, `TypeFP3` and `fdt_implies_typeFP3` (p. 434) say that the list of rules
  and the list of critical pairs are finite. They are not finite derivation type or
  the homological condition `FP₃`. The names are now `HasFiniteStepRuleList` and
  `HasFiniteCriticalPairList`; the old ones are deprecated.
- `squier_generates_all_rweq` (p. 434) is correct: an `RwEq` is a composite of steps
  and their inverses.
- The 33 critical pairs (p. 425) come from the groupoid and structural rules, not
  from all overlaps of the 77 rules.
- `UnivalenceAnalog.lean` (p. 408) does not contain partial univalence. It shows
  that `idToEquiv` depends only on the endpoints, and that it misses the equivalence
  `not` on `Bool`.

### Axiom footprint of the results named for the book

They use only Lean's own axioms, and the library declares none. Most use at most
`propext` and `Quot.sound`. These also use `Classical.choice`: the two
impossibility theorems of (B5), `step_lex_decrease`, `cstep_termination` and
`contractibility₃`.
