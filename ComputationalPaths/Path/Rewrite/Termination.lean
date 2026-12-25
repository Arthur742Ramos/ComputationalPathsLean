/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.Rw
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.LNDEQ
import ComputationalPaths.Path.Rewrite.GroupoidTRS

/-!
# Path orderings and rule ranks for the LND_EQ rules

The paper appeals to Dershowitz's recursive path ordering for termination.  This
file contains two unrelated things.

* `RecursivePathOrdering.PathOrder` is the recursive path ordering with
  lexicographic status on first-order terms.  It is well-founded
  (`PathOrder.wellFounded`) and closed under replacing an argument
  (`PathOrder.arg_congr`).  We write 39 of the 50 rules of `LNDEQ.Rule` as schemas
  on such terms (`RuleSchema`), and prove that 38 of them decrease
  (`RuleSchema.decreases`).  So these 38 rules, applied anywhere in a term,
  terminate (`orientedRules_terminate`).  The remaining schema, `ttsv`, does not
  decrease for any well-founded precedence with this status (`ttsv_not_oriented`).
* `Rule.rank`, `Term.rankLt`, `instRankTerm` and the derivation measures order rule
  names by a number.  They do not compare the two sides of a rule, and termination
  of rewriting does not follow from them.

The schemas are a syntax for the rules, written by hand after `LNDEQ.Builder`.  On
raw paths `Step` does not terminate (`QuotientPathInduction.step_not_wellFounded`).
Termination of all 77 rules on a syntax is not proved here.
-/

namespace ComputationalPaths
namespace Path
namespace Rewrite
namespace Termination

open LNDEQ

universe u

/-!
## Path Length

A simple measure on paths used for termination arguments.
-/

namespace Path

/-- The number of recorded steps of a path. -/
@[simp] noncomputable def stepsLength {A : Type u} {a b : A} (p : Path a b) : Nat :=
  p.steps.length

end Path

/-!
## Rule Precedence

The position of each rule in the list of Definition 3.21 of the paper.
-/

namespace Rule

/-- Numeric ranking compatible with the textual order in Definition 3.21. -/
@[simp] noncomputable def rank : Rule → Nat
  | Rule.sr => 0
  | Rule.ss => 1
  | Rule.tr => 2
  | Rule.tsr => 3
  | Rule.rrr => 4
  | Rule.lrr => 5
  | Rule.slr => 6
  | Rule.srr => 7
  | Rule.slss => 8
  | Rule.slsss => 9
  | Rule.srsr => 10
  | Rule.srrrr => 11
  | Rule.mx2l1 => 12
  | Rule.mx2l2 => 13
  | Rule.mx2r1 => 14
  | Rule.mx2r2 => 15
  | Rule.mx3l => 16
  | Rule.mx3r => 17
  | Rule.mxlam => 18
  | Rule.mxsigmaFst => 19
  | Rule.mxsigmaSnd => 20
  | Rule.mxetaProd => 21
  | Rule.mxcase => 22
  | Rule.mxetaFun => 23
  | Rule.mxetaSigma => 24
  | Rule.stss => 25
  | Rule.ssbl => 26
  | Rule.ssbr => 27
  | Rule.sx => 28
  | Rule.sxss => 29
  | Rule.smss => 30
  | Rule.smfst => 31
  | Rule.smsnd => 32
  | Rule.smcase => 33
  | Rule.smsigma => 34
  | Rule.tsbll => 35
  | Rule.tsbrl => 36
  | Rule.tsblr => 37
  | Rule.tsbrr => 38
  | Rule.tt => 39
  | Rule.ttsv => 40
  | Rule.tstu => 41
  -- Rules 40-47 from Chapter 5 (definitional or homotopy rules)
  | Rule.tf => 42    -- τ(μ(r),μ(s)) = μ(τ(r,s))
  | Rule.cf => 43    -- μ_g(μ_f(p)) = μ_{g∘f}(p)
  | Rule.ci => 44    -- μ_{Id}(p) = p
  | Rule.hp => 45    -- homotopy naturality
  | Rule.mxc => 46   -- product map congruence
  | Rule.mxp => 47   -- μ_f(ρ_x) = ρ_{f(x)}
  | Rule.nxp => 48   -- ν(ρ) = ρ_{f(x)}
  | Rule.xxp => 49   -- ξ(ρ) = ρ

/-- Convenience lemma packaging the well-foundedness of `rank`. -/
@[simp] theorem rank_wellFounded :
    WellFounded fun r₁ r₂ : Rule => rank r₁ < rank r₂ :=
  InvImage.wf rank Nat.lt_wfRel.wf

end Rule

/-!
## Precedence Structure

A structure packaging the precedence data for rules.
-/

/-- A number for each rule name.  This is not a precedence in the sense of the
recursive path ordering, which orders the function symbols of terms; see
`RecursivePathOrdering.PathOrder`. -/
structure Precedence where
  rank : Rule → Nat

namespace Precedence

/-- The numbering by `Rule.rank`. -/
@[simp] noncomputable def default : Precedence :=
  { rank := Rule.rank }

@[simp] theorem wellFounded (P : Precedence) :
    WellFounded fun r₁ r₂ => P.rank r₁ < P.rank r₂ :=
  InvImage.wf P.rank Nat.lt_wfRel.wf

end Precedence

/-!
## LNDEQ Instantiation Extensions

Extensions to `Instantiation` for rule ranking.

Note: The `Witness` structure for normalization has been removed because it
relied on `Step.canon`, which would add an `RwEq` from every path to the
proof-erasing `Path.stepChain p.toEq`.  That is a much stronger relation than
the explicit generated system and would erase all trace distinctions.  It is
not a contradiction with the current one-constructor circle, whose genuine
loop quotient is in fact contractible.  Without such an added rule, witnesses
must be constructed explicitly when needed.
-/

namespace LNDEQ

/-- The rank of the rule that was instantiated. -/
@[simp] noncomputable def Instantiation.rank (i : Instantiation) : Nat :=
  Rule.rank i.rule

end LNDEQ

/-!
## A rank order on rule names

The declarations in this section replace an instantiated rule by its name and a
number.  They are not a recursive path ordering, in spite of their names: a `Term`
here has no subterms, and `rankLt` compares two numbers.  The recursive path ordering
is `PathOrder`, below.
-/

namespace RecursivePathOrdering

/-- A rule name, a path length, or the marker `nf`, which is placed below every rule
name. -/
inductive Symbol where
  | nf
  | rule (r : Rule)
  | pathLen (len : Nat)

namespace Symbol

/-- The number of a symbol: `Rule.rank` shifted by one, with `nf` at zero. -/
@[simp] noncomputable def rank : Symbol → Nat
  | Symbol.nf => 0
  | Symbol.rule r => Rule.rank r + 1
  | Symbol.pathLen len => len

@[simp] theorem rank_pos_of_rule (r : Rule) : 0 < rank (Symbol.rule r) := by
  simp [rank]

@[simp] theorem rank_pathLen (n : Nat) : rank (Symbol.pathLen n) = n := rfl

end Symbol

/-- A symbol with a number.  This is not a first-order term; see `FOTerm`. -/
structure Term where
  symbol : Symbol
  pathLenSum : Nat := 0  -- sum of path lengths for argument weight

namespace Term

/-- Combined measure: symbol rank plus path length contribution. -/
@[simp] noncomputable def measure (t : Term) : Nat :=
  Symbol.rank t.symbol + t.pathLenSum

/-- The rank order: `s` has the smaller symbol rank, and its number is not larger.

This is not the recursive path ordering, which compares the arguments of two terms
recursively.  See `PathOrder`. -/
noncomputable def rankLt (s t : Term) : Prop :=
  Symbol.rank s.symbol < Symbol.rank t.symbol ∧ s.pathLenSum ≤ t.pathLenSum

/-- `rankGt` is the inverse: s is strictly greater than t. -/
noncomputable def rankGt (s t : Term) : Prop := rankLt t s

theorem rankLt_measure {s t : Term} (h : rankLt s t) :
    s.measure < t.measure := by
  rcases h with ⟨hrank, hweight⟩
  simp only [measure]
  omega

theorem rankGt_measure {s t : Term} (h : rankGt s t) :
    t.measure < s.measure := rankLt_measure h

theorem rankLt_wf : WellFounded rankLt := by
  apply WellFounded.intro
  intro t
  induction t using (InvImage.wf measure Nat.lt_wfRel.wf).induction with
  | h x ih =>
    constructor
    intro s hs
    exact ih s (rankLt_measure hs)

end Term

/-- The marker `nf` with number zero.  It is the least element of `measure`. -/
@[simp] noncomputable def canonicalTerm : Term :=
  { symbol := Symbol.nf, pathLenSum := 0 }

namespace LNDEQ

/-- The number of steps of a path, as a symbol. -/
@[simp] noncomputable def pathTerm {A : Type u} {a b : A} (p : Path a b) : Term :=
  { symbol := Symbol.pathLen (Path.stepsLength p), pathLenSum := 0 }

/-- The name of the rule of an instantiation, with the sum of the lengths of its two
sides.  The two sides are not kept apart. -/
@[simp] noncomputable def instRankTerm (i : Instantiation) : Term :=
  { symbol := Symbol.rule i.rule
  , pathLenSum := Path.stepsLength i.p + Path.stepsLength i.q }

/-- The name of every rule ranks above the marker `nf`.

This does not say that firing a rule lowers anything: it compares the rule's name
with a fixed marker, not the source of the step with its target.  For the two sides
of a rule see `RuleSchema.decreases`. -/
theorem nf_rank_lt_rule_rank (i : Instantiation) :
    Term.rankGt (instRankTerm i) canonicalTerm := by
  constructor
  · simp only [instRankTerm, canonicalTerm, Symbol.rank]
    omega
  · simp only [instRankTerm, canonicalTerm]
    omega

end LNDEQ

/-!
## The recursive path ordering on first-order terms

Dershowitz's ordering ("Orderings for term-rewriting systems", 1982) compares the
arguments of equal function symbols as multisets.  We use the version of Kamin and Lévy
(1980), which compares them lexicographically, from left to right.  It is also called
the lexicographic path ordering (Baader and Nipkow, "Term Rewriting and All That",
Section 5.4).  For a precedence on the function symbols, `s = f(s₁, …, sₘ)` is greater
than `t` if one of these holds:

1. some argument `sᵢ` is equal to `t` or greater than `t` (subterm clause);
2. `t = g(t₁, …, tₙ)` with `g` below `f`, and `s` is greater than every `tⱼ`
   (precedence clause);
3. `t = f(t₁, …, tₘ)`, the first argument in which the two lists differ is greater in
   `s`, and `s` is greater than every `tⱼ` (lexicographic clause).
-/

/-- Ground first-order terms: a function symbol applied to a list of terms. -/
inductive FOTerm (σ : Type) where
  | app (f : σ) (args : List (FOTerm σ)) : FOTerm σ

/-- The recursive path ordering with left-to-right lexicographic status.
`PathOrder prec s t` means that `s` is greater than `t`, where `prec g f` means that
the symbol `g` is below `f`. -/
inductive PathOrder {σ : Type} (prec : σ → σ → Prop) : FOTerm σ → FOTerm σ → Prop where
  /-- Subterm clause, for an argument equal to `t`. -/
  | sub_eq {f : σ} {ss : List (FOTerm σ)} {t : FOTerm σ} :
      t ∈ ss → PathOrder prec (.app f ss) t
  /-- Subterm clause, for an argument greater than `t`. -/
  | sub {f : σ} {ss : List (FOTerm σ)} {s t : FOTerm σ} :
      s ∈ ss → PathOrder prec s t → PathOrder prec (.app f ss) t
  /-- Precedence clause. -/
  | prec {f g : σ} {ss ts : List (FOTerm σ)} :
      prec g f → (∀ t ∈ ts, PathOrder prec (.app f ss) t) →
      PathOrder prec (.app f ss) (.app g ts)
  /-- Lexicographic clause: the lists agree on `pre`, and then `s` is greater
  than `t`. -/
  | lex {f : σ} {pre ss ts : List (FOTerm σ)} {s t : FOTerm σ} :
      PathOrder prec s t → ss.length = ts.length →
      (∀ u ∈ pre ++ t :: ts, PathOrder prec (.app f (pre ++ s :: ss)) u) →
      PathOrder prec (.app f (pre ++ s :: ss)) (.app f (pre ++ t :: ts))

namespace PathOrder

variable {σ : Type} {prec : σ → σ → Prop}

/-- A term greater than `g(ts)` is greater than each argument in `ts`. -/
theorem arg_of_app {s : FOTerm σ} {g : σ} {ts : List (FOTerm σ)}
    (h : PathOrder prec s (.app g ts)) {t : FOTerm σ} (ht : t ∈ ts) :
    PathOrder prec s t := by
  generalize hu : FOTerm.app g ts = u at h
  induction h with
  | sub_eq hm => subst hu; exact .sub hm (.sub_eq ht)
  | sub hm _ ih => exact .sub hm (ih hu)
  | prec _ hall _ => cases hu; exact hall t ht
  | lex _ _ hall _ _ => cases hu; exact hall t ht

/-- The ordering is closed under replacing one argument by a smaller term. -/
theorem arg_congr {s t : FOTerm σ} (f : σ) (pre post : List (FOTerm σ))
    (h : PathOrder prec s t) :
    PathOrder prec (.app f (pre ++ s :: post)) (.app f (pre ++ t :: post)) := by
  refine .lex h rfl fun u hu => ?_
  rcases List.mem_append.1 hu with hu | hu
  · exact .sub_eq (List.mem_append_left _ hu)
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact .sub (List.mem_append_right _ (List.mem_cons_self ..)) h
    · exact .sub_eq (List.mem_append_right _ (List.mem_cons_of_mem _ hu))

/-- `ts` is below `ss` in the lexicographic order on lists of one length, and all its
members are accessible. -/
private def ListBelow (prec : σ → σ → Prop) (ts ss : List (FOTerm σ)) : Prop :=
  (∃ (pre ss' ts' : List (FOTerm σ)) (s t : FOTerm σ),
      ss = pre ++ s :: ss' ∧ ts = pre ++ t :: ts' ∧ ss'.length = ts'.length ∧
      PathOrder prec s t) ∧
    ∀ t ∈ ts, Acc (fun t s => PathOrder prec s t) t

private theorem listBelow_acc :
    ∀ (n : Nat) (ss : List (FOTerm σ)), ss.length = n →
      (∀ s ∈ ss, Acc (fun t s => PathOrder prec s t) s) → Acc (ListBelow prec) ss := by
  intro n
  induction n with
  | zero =>
      intro ss hlen _
      refine ⟨_, ?_⟩
      rintro ts ⟨⟨pre, ss', ts', s, t, rfl, -⟩, -⟩
      simp at hlen
  | succ n ihn =>
      intro ss hlen hacc
      cases ss with
      | nil => simp at hlen
      | cons a as =>
          have ha := hacc a (List.mem_cons_self ..)
          have has : ∀ s ∈ as, Acc (fun t s => PathOrder prec s t) s :=
            fun s hs => hacc s (List.mem_cons_of_mem _ hs)
          have hlen' : as.length = n := by simpa using hlen
          clear hacc hlen
          induction ha generalizing as with
          | intro a _ iha =>
              have hasAcc := ihn as hlen' has
              induction hasAcc with
              | intro as _ ihas =>
                  refine ⟨_, ?_⟩
                  rintro ts ⟨⟨pre, ss', ts', s, t, hss, rfl, hl, hst⟩, hall⟩
                  cases pre with
                  | nil =>
                      simp only [List.nil_append, List.cons.injEq] at hss
                      obtain ⟨rfl, rfl⟩ := hss
                      exact iha t hst ts'
                        (fun s hs => hall s (List.mem_cons_of_mem _ hs)) (hl ▸ hlen')
                  | cons b pre =>
                      simp only [List.cons_append, List.cons.injEq] at hss
                      obtain ⟨rfl, rfl⟩ := hss
                      have hall' : ∀ u ∈ pre ++ t :: ts',
                          Acc (fun t s => PathOrder prec s t) u :=
                        fun u hu => hall u (List.mem_cons_of_mem _ hu)
                      refine ihas (pre ++ t :: ts')
                        ⟨⟨pre, ss', ts', s, t, rfl, rfl, hl, hst⟩, hall'⟩ hall' ?_
                      simpa [hl] using hlen'

private theorem app_acc (wf : WellFounded prec) (f : σ) :
    ∀ ss : List (FOTerm σ), (∀ s ∈ ss, Acc (fun t s => PathOrder prec s t) s) →
      Acc (fun t s => PathOrder prec s t) (.app f ss) := by
  induction f using wf.induction with
  | _ f ihf =>
      intro ss hss
      have hlist := listBelow_acc ss.length ss rfl hss
      induction hlist with
      | intro ss _ ihss =>
          refine ⟨_, fun t ht => ?_⟩
          generalize hu : FOTerm.app f ss = u at ht
          induction ht with
          | sub_eq hm => cases hu; exact hss _ hm
          | sub hm h _ => cases hu; exact (hss _ hm).inv h
          | prec hg _ ih => cases hu; exact ihf _ hg _ fun t ht => ih t ht rfl
          | lex h hl _ _ ih =>
              cases hu
              have hall := fun u hu => ih u hu rfl
              exact ihss _ ⟨⟨_, _, _, _, _, rfl, rfl, hl, h⟩, hall⟩ hall

/-- The recursive path ordering is well-founded if the precedence is.  The signature
may be infinite. -/
theorem wellFounded (wf : WellFounded prec) :
    WellFounded fun t s : FOTerm σ => PathOrder prec s t := by
  refine ⟨fun s => ?_⟩
  exact FOTerm.rec (motive_1 := fun s => Acc (fun t s => PathOrder prec s t) s)
    (motive_2 := fun ss => ∀ s ∈ ss, Acc (fun t s => PathOrder prec s t) s)
    (fun f args ih => app_acc wf f args ih)
    (fun _ h => by cases h)
    (fun a as iha ihas s hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact iha
      · exact ihas s hs) s

section Helpers

variable {f g : σ} {a b a' b' t : FOTerm σ} {l : List (FOTerm σ)}

private theorem arg1 : PathOrder prec (.app f (a :: l)) a := .sub_eq (List.mem_cons_self ..)

private theorem arg2 : PathOrder prec (.app f (a :: b :: l)) b :=
  .sub_eq (List.mem_cons_of_mem _ (List.mem_cons_self ..))

private theorem in1 (h : PathOrder prec a t) : PathOrder prec (.app f (a :: l)) t :=
  .sub (List.mem_cons_self ..) h

private theorem in2 (h : PathOrder prec b t) : PathOrder prec (.app f (a :: b :: l)) t :=
  .sub (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h

private theorem prec0 (h : prec g f) : PathOrder prec (.app f l) (.app g []) :=
  .prec h fun _ hu => by cases hu

private theorem prec1 (h : prec g f) (h₁ : PathOrder prec (.app f l) a') :
    PathOrder prec (.app f l) (.app g [a']) :=
  .prec h fun u hu => by
    obtain rfl := List.mem_singleton.1 hu
    exact h₁

private theorem prec2 (h : prec g f) (h₁ : PathOrder prec (.app f l) a')
    (h₂ : PathOrder prec (.app f l) b') : PathOrder prec (.app f l) (.app g [a', b']) :=
  .prec h fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h₁
    · obtain rfl := List.mem_singleton.1 hu
      exact h₂

private theorem congr1 (h : PathOrder prec a a') :
    PathOrder prec (.app f [a]) (.app f [a']) :=
  arg_congr f [] [] h

private theorem lexL (h : PathOrder prec a a') (h₂ : PathOrder prec (.app f [a, b]) b') :
    PathOrder prec (.app f [a, b]) (.app f [a', b']) :=
  .lex (pre := []) h rfl fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact in1 h
    · obtain rfl := List.mem_singleton.1 hu
      exact h₂

private theorem lexR (h : PathOrder prec b b') :
    PathOrder prec (.app f [a, b]) (.app f [a, b']) :=
  arg_congr f [a] [] h

end Helpers

/-- No term is greater than itself. -/
theorem irrefl (wf : WellFounded prec) (s : FOTerm σ) : ¬ PathOrder prec s s := by
  intro h
  induction s using (wellFounded wf).induction with
  | _ s ih => exact ih s h h

end PathOrder

/-- One rewrite step: a pair of `R`, applied at any position in a term. -/
inductive ContextClosure {σ : Type} (R : FOTerm σ → FOTerm σ → Prop) :
    FOTerm σ → FOTerm σ → Prop where
  | root {s t : FOTerm σ} : R s t → ContextClosure R s t
  | arg {s t : FOTerm σ} (f : σ) (pre post : List (FOTerm σ)) :
      ContextClosure R s t →
      ContextClosure R (.app f (pre ++ s :: post)) (.app f (pre ++ t :: post))

/-- If every pair of `R` decreases in a recursive path ordering, rewriting with `R` at
any position terminates. -/
theorem ContextClosure.terminates {σ : Type} {prec : σ → σ → Prop}
    (wf : WellFounded prec) {R : FOTerm σ → FOTerm σ → Prop}
    (hR : ∀ s t, R s t → PathOrder prec s t) :
    WellFounded fun t s : FOTerm σ => ContextClosure R s t := by
  refine Subrelation.wf (fun {t s} h => ?_) (PathOrder.wellFounded wf)
  induction h with
  | root h => exact hR _ _ h
  | arg f pre post _ ih => exact .arg_congr f pre post ih

/-!
## The LND_EQ rules as term schemas

A path expression becomes a term over the signature `Sym`.  A map or a context is a
label on a unary or binary symbol.  The 50 names in `LNDEQ.Rule` split as follows.

* 39 have a schema in `RuleSchema`.
* `mxcase` says that rewriting may be done under a context.  It is an instance of
  `ContextClosure`, not a schema of its own.
* `mxlam`, `smss` and `mxetaFun` bind a variable, so they are not first-order rules.
* `tf`, `cf`, `ci`, `hp`, `mxp`, `nxp` and `xxp` have no `Step`: apart from `hp` they
  hold by computation, and `hp` is proved separately.
* `slsss` and `ssbl`, `ssbr` are the rules `slss`, `tsbll` and `tsbrl` below `symm`.
  They have a schema all the same, and are among the 39.
-/

/-- Names for functions: variables, projections of products and of dependent pairs,
injections, case distinction and the componentwise map of a product. -/
inductive FnName where
  | var (n : Nat)
  | fst
  | snd
  | sigmaFst
  | inl
  | inr
  | case (f g : FnName)
  | prod (f g : FnName)

namespace FnName

/-- Number of constructors of a function name. -/
def size : FnName → Nat
  | .var _ | .fst | .snd | .sigmaFst | .inl | .inr => 1
  | .case f g | .prod f g => f.size + g.size + 1

end FnName

/-- Function symbols of path expressions. -/
inductive Sym where
  /-- An unanalysed path. -/
  | atom (n : Nat)
  | refl
  /-- The one-step path `Path.stepChain h`, to which `mxsigmaFst` and `mxsigmaSnd`
  rewrite. -/
  | chain
  | pair
  | sigmaMk
  /-- `Path.sigmaSnd`, which is not of the form `congrArg f`. -/
  | sigmaSnd
  /-- `DepContext.symmMap`. -/
  | depSymmMap (n : Nat)
  /-- `congrArg f`, or `Context.map`. -/
  | map (f : FnName)
  /-- `DepContext.map`. -/
  | depMap (n : Nat)
  | substLeft (f : FnName)
  | substRight (f : FnName)
  | trans
  | symm

namespace Sym

/-- The main level of a symbol in the precedence. -/
def level : Sym → Nat
  | .atom _ | .refl | .chain => 0
  | .pair | .sigmaMk | .sigmaSnd | .depSymmMap _ => 1
  | .map _ | .depMap _ => 2
  | .substLeft _ | .substRight _ => 3
  | .trans => 4
  | .symm => 5

/-- Within the level of the maps, the size of the function name. -/
def label : Sym → Nat
  | .map f => f.size
  | _ => 0

/-- The precedence `symm > trans > substLeft, substRight > map, depMap > pair, sigmaMk,
… > refl, chain, atom`, where `map f` is above `map g` if `f` is the longer name. -/
def Below (g f : Sym) : Prop :=
  g.level < f.level ∨ (g.level = f.level ∧ g.label < f.label)

theorem below_wellFounded : WellFounded Below :=
  Subrelation.wf
    (fun {g f} (h : Below g f) =>
      show Prod.Lex (· < ·) (· < ·) (g.level, g.label) (f.level, f.label) from
        Prod.lex_def.2 h)
    (InvImage.wf (fun f : Sym => (f.level, f.label))
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

end Sym

namespace PathTerm

/-- Terms for path expressions. -/
abbrev PTerm := FOTerm Sym

/-- The term for an atom. -/
abbrev tAtom (n : Nat) : PTerm := .app (.atom n) []
/-- The term for a reflexive path. -/
abbrev tRefl : PTerm := .app .refl []
/-- The term for a one-step path. -/
abbrev tChain : PTerm := .app .chain []
/-- The term for an inverse. -/
abbrev tSymm (p : PTerm) : PTerm := .app .symm [p]
/-- The term for a composite. -/
abbrev tTrans (p q : PTerm) : PTerm := .app .trans [p, q]
/-- The term for a pair of paths. -/
abbrev tPair (p q : PTerm) : PTerm := .app .pair [p, q]
/-- The term for a dependent pair of paths. -/
abbrev tSigmaMk (p q : PTerm) : PTerm := .app .sigmaMk [p, q]
/-- The term for the second projection of a path of dependent pairs. -/
abbrev tSigmaSnd (p : PTerm) : PTerm := .app .sigmaSnd [p]
/-- The term for `DepContext.symmMap`, for the context with number `n`. -/
abbrev tDepSymmMap (n : Nat) (p : PTerm) : PTerm := .app (.depSymmMap n) [p]
/-- The term for the image of a path under the function `f`. -/
abbrev tMap (f : FnName) (p : PTerm) : PTerm := .app (.map f) [p]
/-- `Path.sigmaFst` is `congrArg Sigma.fst`. -/
abbrev tSigmaFst (p : PTerm) : PTerm := tMap .sigmaFst p
/-- The term for the image of a path under the dependent context with number `n`. -/
abbrev tDepMap (n : Nat) (p : PTerm) : PTerm := .app (.depMap n) [p]
/-- The term for a left substitution in the context `f`. -/
abbrev tSubstLeft (f : FnName) (r p : PTerm) : PTerm := .app (.substLeft f) [r, p]
/-- The term for a right substitution in the context `f`. -/
abbrev tSubstRight (f : FnName) (p t : PTerm) : PTerm := .app (.substRight f) [p, t]

end PathTerm

open PathTerm in
/-- The two sides of the rules of `LNDEQ.Rule` that are first-order rules, after the
instances in `LNDEQ.Builder`.  The variables of a rule are arguments of its constructor
and range over all terms and function names, so `RuleSchema r s t` holds for every
substitution instance of `r`. -/
inductive RuleSchema : Rule → PTerm → PTerm → Prop where
  | sr : RuleSchema .sr (tSymm tRefl) tRefl
  | ss (p) : RuleSchema .ss (tSymm (tSymm p)) p
  | tr (p) : RuleSchema .tr (tTrans p (tSymm p)) tRefl
  | tsr (p) : RuleSchema .tsr (tTrans (tSymm p) p) tRefl
  | rrr (p) : RuleSchema .rrr (tTrans p tRefl) p
  | lrr (p) : RuleSchema .lrr (tTrans tRefl p) p
  | slr (c p) : RuleSchema .slr (tSubstLeft c tRefl p) (tMap c p)
  | srr (c p) : RuleSchema .srr (tSubstRight c p tRefl) (tMap c p)
  | slss (c r p) : RuleSchema .slss (tSubstLeft c (tSubstLeft c r tRefl) p) (tSubstLeft c r p)
  | slsss (c r p) :
      RuleSchema .slsss (tSymm (tSubstLeft c (tSubstLeft c r tRefl) p)) (tSymm (tSubstLeft c r p))
  | srsr (c p t) :
      RuleSchema .srsr (tSubstRight c p (tSubstRight c tRefl t)) (tSubstRight c p t)
  | srrrr (c p t) :
      RuleSchema .srrrr (tSubstRight c tRefl (tSubstRight c p t)) (tSubstRight c p t)
  | mx2l1 (p q) : RuleSchema .mx2l1 (tMap .fst (tPair p q)) p
  | mx2l2 (p q) : RuleSchema .mx2l2 (tMap .fst (tPair p q)) p
  | mx2r1 (p q) : RuleSchema .mx2r1 (tMap .snd (tPair p q)) q
  | mx2r2 (q) : RuleSchema .mx2r2 (tMap .snd (tPair tRefl q)) q
  | mx3l (f g p) : RuleSchema .mx3l (tMap (.case f g) (tMap .inl p)) (tMap f p)
  | mx3r (f g p) : RuleSchema .mx3r (tMap (.case f g) (tMap .inr p)) (tMap g p)
  | mxsigmaFst (p q) : RuleSchema .mxsigmaFst (tSigmaFst (tSigmaMk p q)) tChain
  | mxsigmaSnd (p q) : RuleSchema .mxsigmaSnd (tSigmaSnd (tSigmaMk p q)) tChain
  | mxetaProd (p) : RuleSchema .mxetaProd (tPair (tMap .fst p) (tMap .snd p)) p
  | mxetaSigma (p) : RuleSchema .mxetaSigma (tSigmaMk (tSigmaFst p) (tSigmaSnd p)) p
  | stss (p q) : RuleSchema .stss (tSymm (tTrans p q)) (tTrans (tSymm q) (tSymm p))
  | ssbl (c r p) : RuleSchema .ssbl (tSymm (tTrans r (tMap c p))) (tSymm (tSubstLeft c r p))
  | ssbr (c p t) : RuleSchema .ssbr (tSymm (tTrans (tMap c p) t)) (tSymm (tSubstRight c p t))
  | sx (p) : RuleSchema .sx (tSymm (tMap .inl p)) (tMap .inl (tSymm p))
  | sxss (p q) : RuleSchema .sxss (tSymm (tPair p q)) (tPair (tSymm p) (tSymm q))
  | smfst (p) : RuleSchema .smfst (tSymm (tMap .fst p)) (tMap .fst (tSymm p))
  | smsnd (p) : RuleSchema .smsnd (tSymm (tMap .snd p)) (tMap .snd (tSymm p))
  | smcase (f g p) :
      RuleSchema .smcase (tSymm (tMap (.case f g) p)) (tMap (.case f g) (tSymm p))
  | smsigma (n p) : RuleSchema .smsigma (tSymm (tDepMap n p)) (tDepSymmMap n p)
  | tsbll (c r p) : RuleSchema .tsbll (tTrans r (tMap c p)) (tSubstLeft c r p)
  | tsbrl (c p t) : RuleSchema .tsbrl (tTrans (tMap c p) t) (tSubstRight c p t)
  | tsblr (c r p t) :
      RuleSchema .tsblr (tTrans (tSubstLeft c r p) t) (tTrans r (tSubstRight c p t))
  | tsbrr (c p t u) :
      RuleSchema .tsbrr (tTrans (tSubstRight c p t) u) (tSubstRight c p (tTrans t u))
  | tt (p q r) : RuleSchema .tt (tTrans (tTrans p q) r) (tTrans p (tTrans q r))
  | ttsv (c p v) :
      RuleSchema .ttsv (tTrans (tMap c p) (tTrans (tMap c (tSymm p)) v))
        (tTrans (tMap c (tTrans p (tSymm p))) v)
  | tstu (c p v) :
      RuleSchema .tstu (tTrans (tTrans v (tMap c p)) (tMap c (tSymm p)))
        (tTrans v (tMap c (tTrans p (tSymm p))))
  | mxc (f g p q) :
      RuleSchema .mxc (tMap (.prod f g) (tPair p q)) (tPair (tMap f p) (tMap g q))

open PathTerm in
/-- The rules without a schema are the eleven listed here. -/
theorem hasSchema_iff (r : Rule) :
    (∃ s t, RuleSchema r s t) ↔
      r ∉ [Rule.mxcase, .mxlam, .smss, .mxetaFun, .tf, .cf, .ci, .hp, .mxp, .nxp, .xxp] := by
  constructor
  · rintro ⟨s, t, h⟩
    cases h <;> decide
  · intro hr
    cases r with
    | sr => exact ⟨_, _, .sr⟩
    | ss => exact ⟨_, _, .ss tRefl⟩
    | tr => exact ⟨_, _, .tr tRefl⟩
    | tsr => exact ⟨_, _, .tsr tRefl⟩
    | rrr => exact ⟨_, _, .rrr tRefl⟩
    | lrr => exact ⟨_, _, .lrr tRefl⟩
    | slr => exact ⟨_, _, .slr .fst tRefl⟩
    | srr => exact ⟨_, _, .srr .fst tRefl⟩
    | slss => exact ⟨_, _, .slss .fst tRefl tRefl⟩
    | slsss => exact ⟨_, _, .slsss .fst tRefl tRefl⟩
    | srsr => exact ⟨_, _, .srsr .fst tRefl tRefl⟩
    | srrrr => exact ⟨_, _, .srrrr .fst tRefl tRefl⟩
    | mx2l1 => exact ⟨_, _, .mx2l1 tRefl tRefl⟩
    | mx2l2 => exact ⟨_, _, .mx2l2 tRefl tRefl⟩
    | mx2r1 => exact ⟨_, _, .mx2r1 tRefl tRefl⟩
    | mx2r2 => exact ⟨_, _, .mx2r2 tRefl⟩
    | mx3l => exact ⟨_, _, .mx3l .fst .fst tRefl⟩
    | mx3r => exact ⟨_, _, .mx3r .fst .fst tRefl⟩
    | mxsigmaFst => exact ⟨_, _, .mxsigmaFst tRefl tRefl⟩
    | mxsigmaSnd => exact ⟨_, _, .mxsigmaSnd tRefl tRefl⟩
    | mxetaProd => exact ⟨_, _, .mxetaProd tRefl⟩
    | mxetaSigma => exact ⟨_, _, .mxetaSigma tRefl⟩
    | stss => exact ⟨_, _, .stss tRefl tRefl⟩
    | ssbl => exact ⟨_, _, .ssbl .fst tRefl tRefl⟩
    | ssbr => exact ⟨_, _, .ssbr .fst tRefl tRefl⟩
    | sx => exact ⟨_, _, .sx tRefl⟩
    | sxss => exact ⟨_, _, .sxss tRefl tRefl⟩
    | smfst => exact ⟨_, _, .smfst tRefl⟩
    | smsnd => exact ⟨_, _, .smsnd tRefl⟩
    | smcase => exact ⟨_, _, .smcase .fst .fst tRefl⟩
    | smsigma => exact ⟨_, _, .smsigma 0 tRefl⟩
    | tsbll => exact ⟨_, _, .tsbll .fst tRefl tRefl⟩
    | tsbrl => exact ⟨_, _, .tsbrl .fst tRefl tRefl⟩
    | tsblr => exact ⟨_, _, .tsblr .fst tRefl tRefl tRefl⟩
    | tsbrr => exact ⟨_, _, .tsbrr .fst tRefl tRefl tRefl⟩
    | tt => exact ⟨_, _, .tt tRefl tRefl tRefl⟩
    | ttsv => exact ⟨_, _, .ttsv .fst tRefl tRefl⟩
    | tstu => exact ⟨_, _, .tstu .fst tRefl tRefl⟩
    | mxc => exact ⟨_, _, .mxc .fst .fst tRefl tRefl⟩
    | _ => exact absurd hr (by decide)

open PathOrder in
/-- Every rule with a schema, except `ttsv`, decreases in the recursive path ordering
for the precedence `Sym.Below`. -/
theorem RuleSchema.decreases {r : Rule} {s t : FOTerm Sym} (h : RuleSchema r s t)
    (hr : r ≠ .ttsv) : PathOrder Sym.Below s t := by
  cases h with
  | sr => exact arg1
  | ss => exact in1 arg1
  | tr => exact prec0 (.inl (by decide))
  | tsr => exact prec0 (.inl (by decide))
  | rrr => exact arg1
  | lrr => exact arg2
  | slr => exact prec1 (.inl (by simp [Sym.level])) arg2
  | srr => exact prec1 (.inl (by simp [Sym.level])) arg1
  | slss => exact lexL arg1 arg2
  | slsss => exact congr1 (lexL arg1 arg2)
  | srsr => exact lexR arg2
  | srrrr => exact arg2
  | mx2l1 => exact in1 arg1
  | mx2l2 => exact in1 arg1
  | mx2r1 => exact in1 arg2
  | mx2r2 => exact in1 arg2
  | mx3l => exact prec1 (.inr ⟨rfl, by simp only [Sym.label, FnName.size]; omega⟩) (in1 arg1)
  | mx3r => exact prec1 (.inr ⟨rfl, by simp only [Sym.label, FnName.size]; omega⟩) (in1 arg1)
  | mxsigmaFst => exact prec0 (.inl (by decide))
  | mxsigmaSnd => exact prec0 (.inl (by decide))
  | mxetaProd => exact in1 arg1
  | mxetaSigma => exact in1 arg1
  | stss => exact prec2 (.inl (by decide)) (congr1 arg2) (congr1 arg1)
  | ssbl => exact congr1 (prec2 (.inl (by simp [Sym.level])) arg1 (in2 arg1))
  | ssbr => exact congr1 (prec2 (.inl (by simp [Sym.level])) (in1 arg1) arg2)
  | sx => exact prec1 (.inl (by decide)) (congr1 arg1)
  | sxss => exact prec2 (.inl (by decide)) (congr1 arg1) (congr1 arg2)
  | smfst => exact prec1 (.inl (by decide)) (congr1 arg1)
  | smsnd => exact prec1 (.inl (by decide)) (congr1 arg1)
  | smcase => exact prec1 (.inl (by simp [Sym.level])) (congr1 arg1)
  | smsigma => exact prec1 (.inl (by simp [Sym.level])) (in1 arg1)
  | tsbll => exact prec2 (.inl (by simp [Sym.level])) arg1 (in2 arg1)
  | tsbrl => exact prec2 (.inl (by simp [Sym.level])) (in1 arg1) arg2
  | tsblr => exact lexL arg1 (prec2 (.inl (by simp [Sym.level])) (in1 arg2) arg2)
  | tsbrr => exact prec2 (.inl (by simp [Sym.level])) (in1 arg1) (lexL arg2 arg2)
  | tt => exact lexL arg1 (lexL arg2 arg2)
  | ttsv => exact absurd rfl hr
  | tstu => exact lexL arg1 (prec1 (.inl (by simp [Sym.level])) (lexL (in2 arg1) (in2 arg1)))
  | mxc =>
      exact prec2 (.inl (by simp [Sym.level]))
        (prec1 (.inr ⟨rfl, by simp only [Sym.label, FnName.size]; omega⟩) (in1 arg1))
        (prec1 (.inr ⟨rfl, by simp only [Sym.label, FnName.size]; omega⟩) (in1 arg2))

/-- Rewriting with the 38 rules other than `ttsv` that have a schema, at any position in
a term and with any terms for the variables of the rule, terminates. -/
theorem orientedRules_terminate :
    WellFounded fun t s : FOTerm Sym =>
      ContextClosure (fun s t => ∃ r, r ≠ Rule.ttsv ∧ RuleSchema r s t) s t :=
  ContextClosure.terminates Sym.below_wellFounded
    fun _ _ ⟨_, hr, h⟩ => h.decreases hr

private theorem prec_irrefl {σ : Type} {prec : σ → σ → Prop} (wf : WellFounded prec)
    (f : σ) : ¬ prec f f := by
  intro h
  induction f using wf.induction with
  | _ f ih => exact ih f h h

/-- A list `[a, b]` is split as `pre ++ x :: post` in two ways. -/
private theorem two_split {α : Type} {a b x : α} {pre post : List α}
    (h : [a, b] = pre ++ x :: post) :
    (pre = [] ∧ x = a ∧ post = [b]) ∨ (pre = [a] ∧ x = b ∧ post = []) := by
  match pre with
  | [] =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | [c] =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact .inr ⟨by rw [h.1], h.2.1.symm, h.2.2.symm⟩
  | _ :: _ :: _ => simp at h

/-- A comparison of two binary terms with the same head symbol. -/
private theorem bin_inv {σ : Type} {prec : σ → σ → Prop} (wf : WellFounded prec) {f : σ}
    {a b a' b' : FOTerm σ} (h : PathOrder prec (.app f [a, b]) (.app f [a', b'])) :
    (FOTerm.app f [a', b'] = a ∨ PathOrder prec a (.app f [a', b'])) ∨
    (FOTerm.app f [a', b'] = b ∨ PathOrder prec b (.app f [a', b'])) ∨
    PathOrder prec a a' ∨ (a = a' ∧ PathOrder prec b b') := by
  generalize hs : FOTerm.app f [a, b] = s at h
  generalize ht : FOTerm.app f [a', b'] = t at h
  cases h with
  | sub_eq hm =>
      cases hs
      rcases List.mem_cons.1 hm with h | hm
      · exact .inl (.inl h)
      · exact .inr (.inl (.inl (List.mem_singleton.1 hm)))
  | sub hm h =>
      cases hs
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inl (.inr h)
      · obtain rfl := List.mem_singleton.1 hm
        exact .inr (.inl (.inr h))
  | prec hp _ =>
      cases hs; cases ht
      exact absurd hp (prec_irrefl wf _)
  | lex h _ _ =>
      injection hs with hf hs
      injection ht with _ ht
      rcases two_split hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases two_split ht with ⟨_, rfl, rfl⟩ | ⟨h', -, -⟩
        · exact .inr (.inr (.inl h))
        · cases h'
      · rcases two_split ht with ⟨h', -, -⟩ | ⟨h', rfl, rfl⟩
        · cases h'
        · cases h'; exact .inr (.inr (.inr ⟨rfl, h⟩))

/-- A comparison of two unary terms with the same head symbol. -/
private theorem un_inv {σ : Type} {prec : σ → σ → Prop} (wf : WellFounded prec) {f : σ}
    {a a' : FOTerm σ} (h : PathOrder prec (.app f [a]) (.app f [a'])) :
    FOTerm.app f [a'] = a ∨ PathOrder prec a (.app f [a']) ∨ PathOrder prec a a' := by
  generalize hs : FOTerm.app f [a] = s at h
  generalize ht : FOTerm.app f [a'] = t at h
  cases h with
  | sub_eq hm => cases hs; exact .inl (List.mem_singleton.1 hm)
  | sub hm h => cases hs; obtain rfl := List.mem_singleton.1 hm; exact .inr (.inl h)
  | prec hp _ => cases hs; cases ht; exact absurd hp (prec_irrefl wf _)
  | @lex _ pre _ _ _ _ h _ _ =>
      injection hs with hf hs
      injection ht with _ ht
      match pre with
      | [] =>
          simp only [List.nil_append, List.cons.injEq] at hs ht
          obtain ⟨rfl, -⟩ := hs
          obtain ⟨rfl, -⟩ := ht
          exact .inr (.inr h)
      | _ :: _ => simp at hs

open PathTerm PathOrder in
/-- The rule `ttsv`, `C[p] · (C[p⁻¹] · v) → C[p · p⁻¹] · v`, does not decrease in the
recursive path ordering with left-to-right lexicographic status, whatever the
well-founded precedence and for all terms `p` and `v`.

This is about the ordering, not about the rule: it does not say that adding `ttsv`
makes rewriting loop.  The status can't simply be changed, since `tt` is decreased here
by comparing first arguments first. -/
theorem ttsv_not_oriented {prec : Sym → Sym → Prop} (wf : WellFounded prec)
    (c : FnName) (p v : FOTerm Sym) :
    ¬ PathOrder prec (tTrans (tMap c p) (tTrans (tMap c (tSymm p)) v))
        (tTrans (tMap c (tTrans p (tSymm p))) v) := by
  have irr := irrefl (prec := prec) wf
  -- `C[x]` is not greater than `C[p · p⁻¹]` if `x` is `p` or `p⁻¹`.
  have key : ∀ x ∈ [p, tSymm p], ¬ PathOrder prec (tMap c x) (tMap c (tTrans p (tSymm p))) := by
    intro x hx h
    have inner : ¬ PathOrder prec x (tTrans p (tSymm p)) := fun h => irr _ (h.arg_of_app hx)
    rcases un_inv wf h with h | h | h
    · subst h
      exact irr _ (in1 (.sub_eq hx))
    · exact inner (h.arg_of_app (List.mem_singleton.2 rfl))
    · exact inner h
  have hp : p ∈ [p, tSymm p] := List.mem_cons_self ..
  have hp' : tSymm p ∈ [p, tSymm p] := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hD : tMap c (tTrans p (tSymm p)) ∈ [tMap c (tTrans p (tSymm p)), v] := List.mem_cons_self ..
  have hv : v ∈ [tMap c (tTrans p (tSymm p)), v] := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  intro h
  rcases bin_inv wf h with (h | h) | (h | h) | h | ⟨h, -⟩
  · injection h with h; cases h
  · exact key p hp (h.arg_of_app hD)
  · simp only [FOTerm.app.injEq, List.cons.injEq, and_true, true_and] at h
    cases h.1
  · rcases bin_inv wf h with (h | h) | (h | h) | h | ⟨-, h⟩
    · injection h with h; cases h
    · exact key _ hp' (h.arg_of_app hD)
    · refine irr v ?_
      conv => lhs; rw [← h]
      exact .sub_eq hv
    · exact irr v (h.arg_of_app hv)
    · exact key _ hp' h
    · exact irr v h
  · exact key p hp h
  · simp only [FOTerm.app.injEq, List.cons.injEq, and_true, true_and] at h
    refine irr (tTrans p (tSymm p)) ?_
    conv => rhs; rw [← h]
    exact arg1

/-! ### The groupoid rules on expressions -/

/-- A groupoid expression as a term. -/
def ofExpr : GroupoidTRS.Expr → FOTerm Sym
  | .atom n => PathTerm.tAtom n
  | .refl => PathTerm.tRefl
  | .symm e => PathTerm.tSymm (ofExpr e)
  | .trans e₁ e₂ => PathTerm.tTrans (ofExpr e₁) (ofExpr e₂)

open PathOrder in
/-- Every step of the eight groupoid rules, at any position in an expression, decreases
in the recursive path ordering.  `GroupoidTRS.Expr.step_lex_decrease` proves
termination of the same relation by weights instead. -/
theorem groupoidStep_decreases {e e' : GroupoidTRS.Expr} (h : GroupoidTRS.Expr.Step e e') :
    PathOrder Sym.Below (ofExpr e) (ofExpr e') := by
  induction h with
  | symm_refl => exact RuleSchema.sr.decreases (by decide)
  | symm_symm p => exact (RuleSchema.ss (ofExpr p)).decreases (by decide)
  | trans_refl_left p => exact (RuleSchema.lrr (ofExpr p)).decreases (by decide)
  | trans_refl_right p => exact (RuleSchema.rrr (ofExpr p)).decreases (by decide)
  | trans_symm p => exact (RuleSchema.tr (ofExpr p)).decreases (by decide)
  | symm_trans p => exact (RuleSchema.tsr (ofExpr p)).decreases (by decide)
  | symm_trans_congr p q =>
      exact (RuleSchema.stss (ofExpr p) (ofExpr q)).decreases (by decide)
  | trans_assoc p q r =>
      exact (RuleSchema.tt (ofExpr p) (ofExpr q) (ofExpr r)).decreases (by decide)
  | symm_congr _ ih => exact congr1 ih
  | trans_congr_left r _ ih => exact arg_congr .trans [] [ofExpr r] ih
  | trans_congr_right p _ ih => exact lexR ih

end RecursivePathOrdering

/-!
## Derivation Measures

Complexity measures for derivations (lists of instantiations).
-/

/-- The combined "complexity" of a derivation (list of instantiations) is the
sum of the corresponding rule ranks.  This is bookkeeping, not a termination
measure. -/
noncomputable def derivationComplexity (xs : List Instantiation) : Nat :=
  xs.foldl (fun acc i => acc + LNDEQ.Instantiation.rank i) 0

@[simp] theorem derivationComplexity_nil : derivationComplexity [] = 0 := rfl

theorem derivationComplexity_cons (i : Instantiation)
    (xs : List Instantiation) :
    derivationComplexity (i :: xs) =
      LNDEQ.Instantiation.rank i + derivationComplexity xs := by
  simp only [derivationComplexity, List.foldl_cons]
  have aux : ∀ (acc : Nat) (ys : List Instantiation),
      List.foldl (fun a x => a + LNDEQ.Instantiation.rank x) acc ys =
        acc + List.foldl (fun a x => a + LNDEQ.Instantiation.rank x) 0 ys := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys' ih =>
        simp only [List.foldl_cons]
        rw [ih, ih (0 + LNDEQ.Instantiation.rank y)]
        omega
  rw [aux]
  omega

/-- The rank of the rule name plus the lengths of the two sides. -/
noncomputable def instMeasure (i : Instantiation) : Nat :=
  (RecursivePathOrdering.LNDEQ.instRankTerm i).measure

theorem instMeasure_pos (i : Instantiation) : 0 < instMeasure i := by
  simp only [instMeasure, RecursivePathOrdering.LNDEQ.instRankTerm,
    RecursivePathOrdering.Term.measure, RecursivePathOrdering.Symbol.rank]
  omega

/-- The sum of `instMeasure` over a list of instantiations.  It grows with the list
and says nothing about termination. -/
noncomputable def derivationMeasure (xs : List Instantiation) : Nat :=
  xs.foldl (fun acc i => acc + instMeasure i) 0

@[simp] theorem derivationMeasure_nil : derivationMeasure [] = 0 := rfl

theorem derivationMeasure_cons (i : Instantiation)
    (xs : List Instantiation) :
    derivationMeasure (i :: xs) = instMeasure i + derivationMeasure xs := by
  simp only [derivationMeasure, List.foldl_cons]
  have aux : ∀ (acc : Nat) (ys : List Instantiation),
      List.foldl (fun a x => a + instMeasure x) acc ys =
        acc + List.foldl (fun a x => a + instMeasure x) 0 ys := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys' ih =>
        simp only [List.foldl_cons]
        rw [ih, ih (0 + instMeasure y)]
        omega
  rw [aux]
  omega

theorem derivationMeasure_append (xs ys : List Instantiation) :
    derivationMeasure (xs ++ ys) =
      derivationMeasure xs + derivationMeasure ys := by
  induction xs with
  | nil => simp [derivationMeasure]
  | cons i xs ih =>
      simp only [List.cons_append]
      rw [derivationMeasure_cons, derivationMeasure_cons, ih]
      omega

theorem derivationMeasure_pos_of_cons (i : Instantiation)
    (xs : List Instantiation) :
    0 < derivationMeasure (i :: xs) := by
  rw [derivationMeasure_cons]
  have hpos := instMeasure_pos i
  omega

theorem derivationMeasure_cons_lt (i : Instantiation)
    (xs : List Instantiation) :
    derivationMeasure xs < derivationMeasure (i :: xs) := by
  rw [derivationMeasure_cons]
  have hpos := instMeasure_pos i
  omega

theorem derivationMeasure_append_lt_of_nonempty
    (xs ys : List Instantiation) (h : ys ≠ []) :
    derivationMeasure xs < derivationMeasure (xs ++ ys) := by
  obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil h
  rw [derivationMeasure_append, derivationMeasure_cons]
  have hpos := instMeasure_pos y
  omega

end Termination
end Rewrite
end Path
end ComputationalPaths
