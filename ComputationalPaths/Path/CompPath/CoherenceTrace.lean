/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Rebracketing composites of paths

This module shows which bracketings of a composite of paths are linked by reassociation.

`RwEq` relates any two raw paths with the same endpoints
(`Path/Rewrite/TraceCollapse.lean`), so an `RwEq` between two composites says nothing
beyond the endpoints.  The statements about `Reassoc` can fail, and so can equations
between paths, which compare traces.  A `Reassociation` is a chain of reassociations as
data, so its type says that nothing else is used.

## Key Results

- `macLane_coherence_any_bracketing`: two bracketings are linked by reassociation if and
  only if they compose the same paths in the same order.
- `Bracketing.reassociate`, `Reassociation.toRwEq`: such a link as a chain of
  reassociations, and the `RwEq` between the composites that is built from `trans_assoc`
  and congruence along this chain.
- `Reassoc.comp_eq`: linked bracketings have equal composites, with equal traces.
- `macLane_coherence_4fold_all`: the five bracketings of four paths.

The part of Mac Lane's coherence theorem that says that all diagrams of associators and
unitors commute compares different chains of reassociations.  It is not proved here.  The
two routes of the pentagon and of the triangle are in `Path/CoherenceDerived.lean`.

## References

- Mac Lane, "Categories for the Working Mathematician"
- de Queiroz et al., "Propositional equality, identity types,
  and direct computational paths"
-/

namespace ComputationalPaths
namespace Path
namespace CoherenceTrace

universe u

variable {A : Type u}

/-! ## Bracketings and reassociation -/

/-- A bracketing of a composite of paths: a binary tree with paths as leaves. -/
inductive Bracketing : A → A → Type u
  | leaf {a b : A} (p : Path a b) : Bracketing a b
  | node {a b c : A} (s : Bracketing a b) (t : Bracketing b c) : Bracketing a c

/-- A nonempty list of composable paths. -/
inductive PathChain : A → A → Type u
  | one {a b : A} (p : Path a b) : PathChain a b
  | cons {a b c : A} (p : Path a b) (l : PathChain b c) : PathChain a c

/-- Concatenation of composable lists. -/
def PathChain.append : {a b c : A} → PathChain a b → PathChain b c → PathChain a c
  | _, _, _, .one p, m => .cons p m
  | _, _, _, .cons p l, m => .cons p (l.append m)

theorem PathChain.append_assoc {a b c d : A} (l : PathChain a b) (m : PathChain b c)
    (n : PathChain c d) : (l.append m).append n = l.append (m.append n) := by
  induction l with
  | one p => rfl
  | cons p l ih => exact _root_.congrArg (PathChain.cons p) (ih m)

/-- The bracketing to the right. -/
def PathChain.toRight : {a b : A} → PathChain a b → Bracketing a b
  | _, _, .one p => .leaf p
  | _, _, .cons p l => .node (.leaf p) l.toRight

/-- The composite path that a bracketing describes. -/
noncomputable def Bracketing.comp : {a b : A} → Bracketing a b → Path a b
  | _, _, .leaf p => p
  | _, _, .node s t => trans s.comp t.comp

/-- The paths that a bracketing composes, in order. -/
def Bracketing.chain : {a b : A} → Bracketing a b → PathChain a b
  | _, _, .leaf p => .one p
  | _, _, .node s t => s.chain.append t.chain

/-- Bracketings that are linked by reassociating composites, inside a larger one or not. -/
inductive Reassoc : {a b : A} → Bracketing a b → Bracketing a b → Prop
  | refl {a b : A} (s : Bracketing a b) : Reassoc s s
  | symm {a b : A} {s t : Bracketing a b} : Reassoc s t → Reassoc t s
  | trans {a b : A} {s t u : Bracketing a b} : Reassoc s t → Reassoc t u → Reassoc s u
  | assoc {a b c d : A} (s : Bracketing a b) (t : Bracketing b c) (u : Bracketing c d) :
      Reassoc (.node (.node s t) u) (.node s (.node t u))
  | node {a b c : A} {s s' : Bracketing a b} {t t' : Bracketing b c} :
      Reassoc s s' → Reassoc t t' → Reassoc (.node s t) (.node s' t')

/-- Joining two bracketings to the right and rebracketing to the right. -/
theorem PathChain.toRight_append {a b c : A} (l : PathChain a b) (m : PathChain b c) :
    Reassoc (.node l.toRight m.toRight) (l.append m).toRight := by
  induction l with
  | one p => exact .refl _
  | cons p l ih => exact .trans (.assoc _ _ _) (.node (.refl _) (ih m))

/-- Every bracketing can be reassociated to the right. -/
theorem Bracketing.reassoc_toRight {a b : A} (s : Bracketing a b) :
    Reassoc s s.chain.toRight := by
  induction s with
  | leaf p => exact .refl _
  | node s t ihs iht => exact .trans (.node ihs iht) (s.chain.toRight_append t.chain)

/-- Reassociation keeps the paths and their order. -/
theorem Reassoc.chain_eq {a b : A} {s t : Bracketing a b} (h : Reassoc s t) :
    s.chain = t.chain := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | assoc s t u => exact PathChain.append_assoc _ _ _
  | node _ _ ih₁ ih₂ => simp only [Bracketing.chain, ih₁, ih₂]

/-- Two bracketings are linked by reassociation if and only if they compose the same paths
in the same order.  Mac Lane's theorem says in addition that any two such links agree;
that part is not proved here. -/
theorem macLane_coherence_any_bracketing {a b : A} (s t : Bracketing a b) :
    Reassoc s t ↔ s.chain = t.chain :=
  ⟨Reassoc.chain_eq, fun h =>
    .trans s.reassoc_toRight (h ▸ .symm t.reassoc_toRight)⟩

/-! ### Reassociation as data -/

/-- A chain of reassociations that leads from one bracketing to another: the certificate
behind `Reassoc`, with the same rules. -/
inductive Reassociation : {a b : A} → Bracketing a b → Bracketing a b → Type u
  | refl {a b : A} (s : Bracketing a b) : Reassociation s s
  | symm {a b : A} {s t : Bracketing a b} : Reassociation s t → Reassociation t s
  | trans {a b : A} {s t u : Bracketing a b} :
      Reassociation s t → Reassociation t u → Reassociation s u
  | assoc {a b c d : A} (s : Bracketing a b) (t : Bracketing b c) (u : Bracketing c d) :
      Reassociation (.node (.node s t) u) (.node s (.node t u))
  | node {a b c : A} {s s' : Bracketing a b} {t t' : Bracketing b c} :
      Reassociation s s' → Reassociation t t' → Reassociation (.node s t) (.node s' t')

/-- The rewrite of the composites along a chain of reassociations.  Each rule goes to the
rule of `RwEq` with the same meaning, so `trans_assoc` is the only rewrite rule used, inside
composites or not. -/
noncomputable def Reassociation.toRwEq : {a b : A} → {s t : Bracketing a b} →
    Reassociation s t → RwEq s.comp t.comp
  | _, _, _, _, .refl s => RwEq.refl s.comp
  | _, _, _, _, .symm h => RwEq.symm h.toRwEq
  | _, _, _, _, .trans h k => RwEq.trans h.toRwEq k.toRwEq
  | _, _, _, _, .assoc s t u => RwEq.step (Step.trans_assoc s.comp t.comp u.comp)
  | _, _, _, _, .node h k => rweq_trans_congr h.toRwEq k.toRwEq

/-- The chain of `PathChain.toRight_append`. -/
def PathChain.reassociateAppend : {a b c : A} → (l : PathChain a b) → (m : PathChain b c) →
    Reassociation (.node l.toRight m.toRight) (l.append m).toRight
  | _, _, _, .one _, _ => .refl _
  | _, _, _, .cons _ l, m => .trans (.assoc _ _ _) (.node (.refl _) (l.reassociateAppend m))

/-- The chain of `Bracketing.reassoc_toRight`, by recursion on the tree. -/
def Bracketing.reassociateToRight : {a b : A} → (s : Bracketing a b) →
    Reassociation s s.chain.toRight
  | _, _, .leaf _ => .refl _
  | _, _, .node s t => .trans (.node s.reassociateToRight t.reassociateToRight)
      (s.chain.reassociateAppend t.chain)

/-- Two bracketings of the same paths in the same order are joined by an explicit chain of
reassociations.  With `Reassociation.toRwEq` this gives the rewrite between the composites. -/
def Bracketing.reassociate {a b : A} (s t : Bracketing a b) (h : s.chain = t.chain) :
    Reassociation s t :=
  .trans s.reassociateToRight (h ▸ .symm t.reassociateToRight)

/-- A chain of reassociations links its two ends. -/
theorem Reassociation.toReassoc {a b : A} {s t : Bracketing a b} (h : Reassociation s t) :
    Reassoc s t := by
  induction h with
  | refl s => exact .refl s
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | assoc s t u => exact .assoc s t u
  | node _ _ ih₁ ih₂ => exact .node ih₁ ih₂

/-- `Reassoc` says that there is a chain of reassociations. -/
theorem reassoc_iff_nonempty {a b : A} (s t : Bracketing a b) :
    Reassoc s t ↔ Nonempty (Reassociation s t) :=
  ⟨fun h => ⟨s.reassociate t h.chain_eq⟩, fun ⟨h⟩ => h.toReassoc⟩

/-- Linked bracketings have equal composites.  This compares the traces: `trans` is
associative as an operation on lists of steps. -/
theorem Reassoc.comp_eq {a b : A} {s t : Bracketing a b} (h : Reassoc s t) :
    s.comp = t.comp := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | assoc s t u => exact Path.trans_assoc s.comp t.comp u.comp
  | node _ _ ih₁ ih₂ => simp only [Bracketing.comp, ih₁, ih₂]

/-- The other four bracketings of four paths are linked by reassociation to `p(q(rs))`. -/
theorem macLane_coherence_4fold_all {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    let right : Bracketing a e := .node (.leaf p) (.node (.leaf q) (.node (.leaf r) (.leaf s)))
    -- ((pq)r)s
    Reassoc (.node (.node (.node (.leaf p) (.leaf q)) (.leaf r)) (.leaf s)) right ∧
    -- (p(qr))s
    Reassoc (.node (.node (.leaf p) (.node (.leaf q) (.leaf r))) (.leaf s)) right ∧
    -- p((qr)s)
    Reassoc (.node (.leaf p) (.node (.node (.leaf q) (.leaf r)) (.leaf s))) right ∧
    -- (pq)(rs)
    Reassoc (.node (.node (.leaf p) (.leaf q)) (.node (.leaf r) (.leaf s))) right := by
  simp only [macLane_coherence_any_bracketing]
  exact ⟨rfl, rfl, rfl, rfl⟩

end CoherenceTrace
end Path
end ComputationalPaths
