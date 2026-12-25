/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Syntax
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-!
# Base paths as words

`word p` is the word of a base path `p` in the free group on all edges of the graph.
`baseEq_iff_word`: two base paths with the same ends are equal by the groupoid laws exactly
when their words are equal in the free group.  So a groupoid law between base paths can be
checked by a computation in a group, and the loops at a vertex are a subgroup of a free
group.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}}

variable (G) in
/-- All edges, with their ends. -/
structure Graph.Edges where
  /-- The start of the edge. -/
  dom : G.Vertex
  /-- The end of the edge. -/
  cod : G.Vertex
  /-- The edge. -/
  edge : G.Edge dom cod

namespace BasePath

/-- The word of a base path in the free group on all edges. -/
def word : {v w : G.Vertex} → BasePath G v w → FreeGroup G.Edges
  | _, _, .edge e => .of ⟨_, _, e⟩
  | _, _, .refl _ => 1
  | _, _, .symm p => p.word⁻¹
  | _, _, .trans p q => p.word * q.word

end BasePath

theorem BaseEq.word_eq {v w : G.Vertex} {p q : BasePath G v w} (h : BaseEq p q) :
    p.word = q.word := by
  induction h with
  | rfl => rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [BasePath.word, ih]
  | trans_congr _ _ ih ih' => simp only [BasePath.word, ih, ih']
  | _ => simp [BasePath.word, mul_assoc]

/-- `Spells L p`: the base path `p` runs through the letters of `L`, bracketed to the right. -/
inductive Spells : List (G.Edges × Bool) → {v w : G.Vertex} → BasePath G v w → Prop
  | nil (v : G.Vertex) : Spells [] (.refl v)
  | pos {v w x : G.Vertex} (e : G.Edge v w) {L} {p : BasePath G w x} (h : Spells L p) :
      Spells ((⟨v, w, e⟩, true) :: L) ((BasePath.edge e).trans p)
  | neg {v w x : G.Vertex} (e : G.Edge v w) {L} {p : BasePath G v x} (h : Spells L p) :
      Spells ((⟨v, w, e⟩, false) :: L) ((BasePath.edge e).symm.trans p)

namespace Spells

variable {v w x : G.Vertex}

/-- Two paths with the same ends that run through the same letters are equal. -/
theorem unique {L : List (G.Edges × Bool)} {p : BasePath G v w} (h : Spells L p) :
    ∀ {q : BasePath G v w}, Spells L q → p = q := by
  induction h with
  | nil => intro q h; cases h; rfl
  | pos e _ ih => intro q h; cases h with | pos _ h => rw [ih h]
  | neg e _ ih => intro q h; cases h with | neg _ h => rw [ih h]

/-- Compose two paths that run through lists of letters. -/
theorem append {L L' : List (G.Edges × Bool)} {p : BasePath G v w} (h : Spells L p) :
    ∀ {q : BasePath G w x}, Spells L' q →
      ∃ r : BasePath G v x, Spells (L ++ L') r ∧ BaseEq (p.trans q) r := by
  induction h with
  | nil => intro q h; exact ⟨q, h, .refl_trans q⟩
  | pos e _ ih =>
      intro q h
      obtain ⟨r, hr, e'⟩ := ih h
      exact ⟨_, hr.pos e, .tr (.assoc _ _ _) (.trans_congr (.rfl _) e')⟩
  | neg e _ ih =>
      intro q h
      obtain ⟨r, hr, e'⟩ := ih h
      exact ⟨_, hr.neg e, .tr (.assoc _ _ _) (.trans_congr (.rfl _) e')⟩

/-- One cancellation in the list of letters. -/
theorem step {L L' : List (G.Edges × Bool)} {p : BasePath G v w} (h : Spells L p)
    (s : FreeGroup.Red.Step L L') : ∃ q : BasePath G v w, Spells L' q ∧ BaseEq p q := by
  cases s with | @not L₁ L₂ a b =>
  induction L₁ generalizing v with
  | nil =>
      cases h with
      | pos e h =>
          cases h with | neg _ h =>
          exact ⟨_, h, .tr (.sym (.assoc _ _ _)) (.tr (.trans_congr (.trans_symm _) (.rfl _))
            (.refl_trans _))⟩
      | neg e h =>
          cases h with | pos _ h =>
          exact ⟨_, h, .tr (.sym (.assoc _ _ _)) (.tr (.trans_congr (.symm_trans _) (.rfl _))
            (.refl_trans _))⟩
  | cons c L₁ ih =>
      cases h with
      | pos e h =>
          obtain ⟨q, hq, k⟩ := ih h
          exact ⟨_, hq.pos e, .trans_congr (.rfl _) k⟩
      | neg e h =>
          obtain ⟨q, hq, k⟩ := ih h
          exact ⟨_, hq.neg e, .trans_congr (.rfl _) k⟩

theorem red {L L' : List (G.Edges × Bool)} {p : BasePath G v w} (h : Spells L p)
    (s : FreeGroup.Red L L') : ∃ q : BasePath G v w, Spells L' q ∧ BaseEq p q := by
  induction s with
  | refl => exact ⟨p, h, .rfl p⟩
  | tail _ s ih =>
      obtain ⟨q, hq, k⟩ := ih
      obtain ⟨r, hr, k'⟩ := hq.step s
      exact ⟨r, hr, k.tr k'⟩

/-- The reverse of a path that runs through a list of letters. -/
theorem symm {L : List (G.Edges × Bool)} {p : BasePath G v w} (h : Spells L p) :
    ∃ q : BasePath G w v, Spells (FreeGroup.invRev L) q ∧ BaseEq p.symm q := by
  have key : ∀ {v w : G.Vertex} (p : BasePath G v w) {x : G.Vertex} (q : BasePath G w x),
      BaseEq (p.trans q).symm (q.symm.trans p.symm) := fun p _ q => by
    have h : BaseEq ((p.trans q).trans (q.symm.trans p.symm)) (.refl _) :=
      .tr (.assoc _ _ _) (.tr (.trans_congr (.rfl _) (.tr (.sym (.assoc _ _ _))
        (.tr (.trans_congr (.trans_symm _) (.rfl _)) (.refl_trans _)))) (.trans_symm _))
    exact .tr (.sym (.trans_refl _)) (.tr (.trans_congr (.rfl _) h.sym)
      (.tr (.sym (.assoc _ _ _)) (.tr (.trans_congr (.symm_trans _) (.rfl _)) (.refl_trans _))))
  have inv : ∀ {v w : G.Vertex} (p : BasePath G v w), BaseEq p.symm.symm p := fun p =>
    .tr (.sym (.trans_refl _)) (.tr (.trans_congr (.rfl _) (.sym (.symm_trans p)))
      (.tr (.sym (.assoc _ _ _)) (.tr (.trans_congr (.symm_trans _) (.rfl _)) (.refl_trans _))))
  induction h with
  | nil v => exact ⟨_, .nil v, .tr (.sym (.refl_trans _)) (.trans_symm _)⟩
  | pos e _ ih =>
      obtain ⟨q, hq, k⟩ := ih
      obtain ⟨r, hr, k'⟩ := hq.append ((Spells.nil _).neg e)
      refine ⟨r, by simpa [FreeGroup.invRev] using hr, .tr (key _ _) (.tr ?_ k')⟩
      exact .trans_congr k (.sym (.trans_refl _))
  | neg e _ ih =>
      obtain ⟨q, hq, k⟩ := ih
      obtain ⟨r, hr, k'⟩ := hq.append ((Spells.nil _).pos e)
      refine ⟨r, by simpa [FreeGroup.invRev] using hr, .tr (key _ _) (.tr ?_ k')⟩
      exact .trans_congr k (.tr (inv _) (.sym (.trans_refl _)))

end Spells

/-- Every base path is equal to one that runs through a list of letters for its word. -/
theorem BasePath.exists_spells {v w : G.Vertex} (p : BasePath G v w) :
    ∃ L, ∃ q : BasePath G v w, Spells L q ∧ BaseEq p q ∧ FreeGroup.mk L = p.word := by
  induction p with
  | edge e => exact ⟨_, _, (Spells.nil _).pos e, .sym (.trans_refl _), rfl⟩
  | refl v => exact ⟨_, _, .nil v, .rfl _, rfl⟩
  | symm p ih =>
      obtain ⟨L, q, hq, k, e⟩ := ih
      obtain ⟨r, hr, k'⟩ := hq.symm
      exact ⟨_, r, hr, .tr (.symm_congr k) k', by rw [word, ← e, FreeGroup.inv_mk]⟩
  | trans p q ih ih' =>
      obtain ⟨L, r, hr, k, e⟩ := ih
      obtain ⟨L', r', hr', k', e'⟩ := ih'
      obtain ⟨s, hs, k''⟩ := hr.append hr'
      exact ⟨_, s, hs, .tr (.trans_congr k k') k'', by rw [word, ← e, ← e', FreeGroup.mul_mk]⟩

/-- **Base paths are words.**  Two base paths with the same ends are equal by the groupoid laws
exactly when their words are equal in the free group on all edges. -/
theorem baseEq_iff_word {v w : G.Vertex} {p q : BasePath G v w} :
    BaseEq p q ↔ p.word = q.word := by
  refine ⟨BaseEq.word_eq, fun h => ?_⟩
  obtain ⟨L, r, hr, k, e⟩ := p.exists_spells
  obtain ⟨L', r', hr', k', e'⟩ := q.exists_spells
  obtain ⟨M, s, s'⟩ := FreeGroup.Red.exact.1 (e.trans (h.trans e'.symm))
  obtain ⟨t, ht, l⟩ := hr.red s
  obtain ⟨t', ht', l'⟩ := hr'.red s'
  rw [ht.unique ht'] at l
  exact k.tr (l.tr (l'.sym.tr k'.sym))

/-- Prove a groupoid law between base paths by a computation in the free group. -/
macro "base_law" : tactic =>
  `(tactic| exact baseEq_iff_word.2 (by simp only [BasePath.word]; group))

/-- Paths between words, for paths that are equal by the groupoid laws. -/
noncomputable def wordPath {v w : G.Vertex} {p q : BasePath G v w} (h : BaseEq p q) :
    Path p.word q.word := Path.stepChain h.word_eq

end ComputationalPaths.TypedPath
