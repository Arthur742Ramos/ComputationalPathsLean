/-
# Pentagon, triangle and rebracketing of path composites

This module writes out the two routes of the pentagon and of the triangle as chains
of rewrite steps, and shows which bracketings of a composite are linked by
reassociation.

`RwEq` and `Rw` relate any two raw paths with the same endpoints
(`Path/Rewrite/TraceCollapse.lean`), so a statement of the form `RwEq p q` below says
nothing beyond the endpoints: only the steps in its proof carry information.  The
statements about `Reassoc` can fail, and so can equations between paths, which compare
traces.  A `Reassociation` is a chain of reassociations as data, so its type says that
nothing else is used.

The traces are lists of labels written by hand.  They describe the steps of the proofs
next to them and are not computed from these proofs.

## Key Results

- `pentagon_left_path`, `pentagon_right_path`: the two routes of the pentagon, with two
  and three steps.
- `triangle_top_right`, `triangle_left`: the two routes of the triangle.
- `pentagonTrace`, `triangleTrace`: labels for the steps of these routes.
- `macLane_coherence_any_bracketing`: two bracketings are linked by reassociation if and
  only if they compose the same paths in the same order.
- `Bracketing.reassociate`, `Reassociation.toRwEq`: such a link as a chain of
  reassociations, and the `RwEq` between the composites that is built from `trans_assoc`
  and congruence along this chain.
- `Reassoc.comp_eq`: linked bracketings have equal composites, with equal traces.

The part of Mac Lane's coherence theorem that says that all diagrams of associators and
unitors commute compares different chains of reassociations.  It is not proved here.

## References

- Mac Lane, "Categories for the Working Mathematician"
- de Queiroz et al., "Propositional equality, identity types,
  and direct computational paths"
-/

import ComputationalPaths.Path.MonoidalCoherence
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.CoherenceDerived

set_option maxHeartbeats 800000

namespace ComputationalPaths
namespace Path
namespace CoherenceTrace

open _root_.ComputationalPaths.Path.Step MonoidalCoherence

universe u

variable {A : Type u}

/-! ## Coherence trace data structures -/

/-- A labeled step in a coherence trace. -/
structure CoherenceStep where
  /-- Rule name (e.g., "associator", "left_unitor"). -/
  rule : String
  /-- Human-readable description of the transformation. -/
  description : String
  deriving Inhabited, Repr

/-- A coherence trace: a list of labels.  Nothing ties it to a derivation. -/
noncomputable def CoherenceTraceData : Type := List CoherenceStep

/-! ## Pentagon identity trace -/

/-- Labels, written by hand, for the five steps on the two routes of the pentagon: two
steps on the left route and three on the right one.

The pentagon identity states that the following diagram commutes:
```
  ((a⊗b)⊗c)⊗d
       |                    \
  α_{a⊗b,c,d}              α_{a,b,c}⊗id_d
       |                    \
  (a⊗b)⊗(c⊗d)         (a⊗(b⊗c))⊗d
       |                    |
  α_{a,b,c⊗d}          α_{a,b⊗c,d}
       |                    |
  a⊗(b⊗(c⊗d))  ←───  a⊗((b⊗c)⊗d)
                  id_a⊗α_{b,c,d}
```

In our path algebra, the tensor is path composition and the associator
is `trans_assoc`. The 5 steps are:
1. `((pq)r)s → (pq)(rs)` — outer associator
2. `(pq)(rs) → p(q(rs))` — inner associator
Then the other side:
3. `((pq)r)s → (p(qr))s` — left associator under congr_left
4. `(p(qr))s → p((qr)s)` — outer associator
5. `p((qr)s) → p(q(rs))` — inner associator under congr_right
Both routes end at `p(q(rs))`; see `pentagon_left_path` and `pentagon_right_path`. -/
noncomputable def pentagonTrace : CoherenceTraceData :=
  [ { rule := "trans_assoc"
      description := "((p⬝q)⬝r)⬝s ▷ (p⬝q)⬝(r⬝s)  [outer α]" }
  , { rule := "trans_assoc"
      description := "(p⬝q)⬝(r⬝s) ▷ p⬝(q⬝(r⬝s))  [inner α]" }
  , { rule := "trans_assoc + congr_left"
      description := "((p⬝q)⬝r)⬝s ▷ (p⬝(q⬝r))⬝s  [left α under congr]" }
  , { rule := "trans_assoc"
      description := "(p⬝(q⬝r))⬝s ▷ p⬝((q⬝r)⬝s)  [outer α]" }
  , { rule := "trans_assoc + congr_right"
      description := "p⬝((q⬝r)⬝s) ▷ p⬝(q⬝(r⬝s))  [inner α under congr]" }
  ]

theorem pentagonTrace_length : pentagonTrace.length = 5 := by rfl

/-! ## Pentagon identity proofs -/

/-- The left path of the pentagon: two associators.
    `((pq)r)s → (pq)(rs) → p(q(rs))` -/
theorem pentagon_left_path {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    Rw (trans (trans (trans p q) r) s)
       (trans p (trans q (trans r s))) := by
  apply Rw.tail
  · exact rw_of_step (Step.trans_assoc (trans p q) r s)
  · exact Step.trans_assoc p q (trans r s)

/-- The right path of the pentagon: three associators.
    `((pq)r)s → (p(qr))s → p((qr)s) → p(q(rs))` -/
theorem pentagon_right_path {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    Rw (trans (trans (trans p q) r) s)
       (trans p (trans q (trans r s))) := by
  apply Rw.tail
  · apply Rw.tail
    · apply Rw.tail
      · exact Rw.refl _
      · exact Step.trans_congr_left s (Step.trans_assoc p q r)
    · exact Step.trans_assoc p (trans q r) s
  · exact Step.trans_congr_right p (Step.trans_assoc q r s)

/-- The `RwEq` given by the left route of the pentagon. -/
noncomputable def pentagon_coherence {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    RwEq (trans (trans (trans p q) r) s)
         (trans p (trans q (trans r s))) :=
  rweq_of_rw (pentagon_left_path p q r s)

/-- The `RwEq` given by the right route of the pentagon. -/
noncomputable def pentagon_coherence_right {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    RwEq (trans (trans (trans p q) r) s)
         (trans p (trans q (trans r s))) :=
  rweq_of_rw (pentagon_right_path p q r s)

/-- The left route of the pentagon followed by the right one backwards. -/
noncomputable def pentagon_left_right_coherence {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    RwEq (trans (trans (trans p q) r) s)
         (trans (trans (trans p q) r) s) :=
  rweq_trans (pentagon_coherence p q r s)
    (rweq_symm (pentagon_coherence_right p q r s))

/-- The left route again.  The statement doesn't mention `pentagonTrace`. -/
noncomputable def pentagonTrace_soundness {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    RwEq (trans (trans (trans p q) r) s)
         (trans p (trans q (trans r s))) :=
  pentagon_coherence p q r s

/-- Pentagon coherence via the existing library theorem. -/
noncomputable def pentagon_coherence' {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    RwEq (trans (trans (trans p q) r) s)
         (trans p (trans q (trans r s))) :=
  CoherenceDerived.rweq_pentagon_full p q r s

/-! ## Triangle identity trace -/

/-- Labels, written by hand, for the three steps on the two routes of the triangle: two on
the first route and one on the second.

The triangle identity states:
```
  (p⊗I)⊗q  ──α──→  p⊗(I⊗q)
       |                |
    ρ⊗id_q          id_p⊗λ
       |                |
       p⊗q  ════════  p⊗q
```

In path algebra:
1. `(p⬝refl)⬝q → p⬝(refl⬝q)` — associator
2. `p⬝(refl⬝q) → p⬝q` — left unitor under right congruence
Or alternatively:
3. `(p⬝refl)⬝q → p⬝q` — right unitor under left congruence -/
noncomputable def triangleTrace : CoherenceTraceData :=
  [ { rule := "trans_assoc"
      description := "(p⬝refl)⬝q ▷ p⬝(refl⬝q)  [associator]" }
  , { rule := "trans_refl_left + congr_right"
      description := "p⬝(refl⬝q) ▷ p⬝q  [left unitor under congr]" }
  , { rule := "trans_refl_right + congr_left"
      description := "(p⬝refl)⬝q ▷ p⬝q  [right unitor under congr, alternative]" }
  ]

theorem triangleTrace_length : triangleTrace.length = 3 := by rfl

/-! ## Triangle identity proofs -/

/-- The top-right path of the triangle: associator then left unitor. -/
theorem triangle_top_right {a b c : A}
    (p : Path a b) (q : Path b c) :
    Rw (trans (trans p (refl b)) q)
       (trans p q) := by
  apply Rw.tail
  · exact rw_of_step (Step.trans_assoc p (refl b) q)
  · exact Step.trans_congr_right p (Step.trans_refl_left q)

/-- The left path of the triangle: right unitor under left congruence. -/
theorem triangle_left {a b c : A}
    (p : Path a b) (q : Path b c) :
    Rw (trans (trans p (refl b)) q)
       (trans p q) :=
  rw_of_step (Step.trans_congr_left q (Step.trans_refl_right p))

/-- The `RwEq` given by the route through the associator. -/
noncomputable def triangle_coherence {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEq (trans (trans p (refl b)) q)
         (trans p q) :=
  rweq_of_rw (triangle_top_right p q)

/-- Triangle coherence via the left route explicitly. -/
noncomputable def triangle_coherence_left {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEq (trans (trans p (refl b)) q)
         (trans p q) :=
  rweq_of_rw (triangle_left p q)

/-- Triangle coherence via the right route explicitly. -/
noncomputable def triangle_coherence_right {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEq (trans (trans p (refl b)) q)
         (trans p q) :=
  rweq_of_rw (triangle_top_right p q)

/-- One route of the triangle followed by the other one backwards. -/
noncomputable def triangle_left_right_coherence {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEq (trans (trans p (refl b)) q)
         (trans (trans p (refl b)) q) :=
  rweq_trans (triangle_coherence_right p q)
    (rweq_symm (triangle_coherence_left p q))

/-- The route through the associator again.  The statement doesn't mention
`triangleTrace`. -/
noncomputable def triangleTrace_soundness {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEq (trans (trans p (refl b)) q)
         (trans p q) :=
  triangle_coherence_right p q

/-- Triangle coherence via the existing library theorem. -/
noncomputable def triangle_coherence' {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEq (trans (trans p (refl b)) q)
         (trans p q) :=
  CoherenceDerived.rweq_triangle_full p q

/-! ## Rebracketing longer composites -/

/-- The composite `((pq)r)s` is related to `p(q(rs))`.  This is the common source and target
of the two routes of the pentagon; the routes themselves are not compared. -/
noncomputable def coherence_parallel_rweq {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    RwEq (trans (trans (trans p q) r) s)
         (trans p (trans q (trans r s))) :=
  CoherenceDerived.rweq_pentagon_full p q r s

/-- For five paths, `((pq)r)(st)` is related to `p(q(r(st)))`. -/
noncomputable def coherence_5fold {a b c d e f : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e)
    (t : Path e f) :
    RwEq (trans (trans (trans p q) r) (trans s t))
         (trans p (trans q (trans r (trans s t)))) :=
  PathAlgebraDerived.rweq_trans_four_assoc p q r (trans s t)

/-- The same relation as `coherence_parallel_rweq`.  Despite the name this is a 2-cell: a
3-cell would compare the two routes of the pentagon, as `pentagonCoherence` in
`Path/OmegaGroupoid.lean` does. -/
noncomputable def coherence_3cell_pentagon {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    RwEq (trans (trans (trans p q) r) s)
         (trans p (trans q (trans r s))) :=
  coherence_parallel_rweq p q r s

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

/-! ## Labels for the two routes of the pentagon -/

/-- Labels, written by hand, for the two steps of `pentagon_left_path`. -/
noncomputable def pentagonLeftTrace : CoherenceTraceData :=
  [ { rule := "trans_assoc", description := "((pq)r)s → (pq)(rs)" }
  , { rule := "trans_assoc", description := "(pq)(rs) → p(q(rs))" }
  ]

/-- Labels, written by hand, for the three steps of `pentagon_right_path`. -/
noncomputable def pentagonRightTrace : CoherenceTraceData :=
  [ { rule := "trans_assoc + congr_left", description := "((pq)r)s → (p(qr))s" }
  , { rule := "trans_assoc", description := "(p(qr))s → p((qr)s)" }
  , { rule := "trans_assoc + congr_right", description := "p((qr)s) → p(q(rs))" }
  ]

/-- The first list has two labels. -/
theorem pentagonLeftTrace_length : pentagonLeftTrace.length = 2 := by rfl

/-- The second list has three labels. -/
theorem pentagonRightTrace_length : pentagonRightTrace.length = 3 := by rfl

/-- The two lists have five labels together.  This counts labels only; that both routes end
at `p(q(rs))` is in the types of `pentagon_left_path` and `pentagon_right_path`. -/
theorem pentagonTraces_agree : pentagonLeftTrace.length + pentagonRightTrace.length = 5 := by
  rfl

end CoherenceTrace
end Path
end ComputationalPaths
