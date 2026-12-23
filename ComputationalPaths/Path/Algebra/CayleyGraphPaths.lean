/-
# Cayley Graphs via Computational Paths

The Cayley graph of a group given by generators and a congruence on words.  A
`GroupPresentation` relates two words if they are equal in the group; its vertices are the
classes of words (`CayleyVertex`), and `vertexMul` multiplies by a generator on the right.

## Main results

- `rel_append`, `rel_inv_append`, `rel_inv`: the classes of words form a group
- `wordDist`: the word metric, the least number of generators that lead from one vertex to
  another.  `vertexMetric` is the distance from the identity
- `wordDist_mk`: `d(u, v) = |u⁻¹ v|`
- `geodesic_iff`, `not_geodesic_cancel`: a word is geodesic if its length is the distance
  that it covers; `g g⁻¹` is not geodesic
- `freeAbelian`: the free abelian group on a set of generators, with the word metric
  computed for ranks one and two (`freeAbelian_unit_dist`, `freeAbelian_bool_dist`)

## References

- de Queiroz et al., "Propositional equality, identity types, and direct
  computational paths", SAJL 2016
- Hatcher, "Algebraic Topology", Section 1.2
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import Batteries.Tactic.Alias

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace CayleyGraphPaths

universe u

/-! ## Words in generators -/

/-- Signed generators with formal inverses. -/
inductive SignedGen (Gen : Type u) : Type u where
  | pos : Gen -> SignedGen Gen
  | neg : Gen -> SignedGen Gen

namespace SignedGen

/-- Invert a signed generator. -/
noncomputable def inv {Gen : Type u} : SignedGen Gen -> SignedGen Gen
  | pos g => neg g
  | neg g => pos g

end SignedGen

/-- Words in signed generators. -/
abbrev Word (Gen : Type u) : Type u := List (SignedGen Gen)

namespace Word

/-- Append a generator to the right of a word. -/
noncomputable def appendGen {Gen : Type u} (w : Word Gen) (g : SignedGen Gen) : Word Gen :=
  w ++ [g]

/-- Invert a word by reversing and flipping signs. -/
noncomputable def inv {Gen : Type u} (w : Word Gen) : Word Gen :=
  w.reverse.map SignedGen.inv

@[simp] theorem length_appendGen {Gen : Type u} (w : Word Gen) (g : SignedGen Gen) :
    (appendGen w g).length = w.length + 1 := by
  simp [appendGen]

end Word

/-! ## Group presentations and Cayley vertices -/

/-- A group given by generators and a relation on words.  `Rel u v` says that `u` and `v` are
equal in the group: it is an equivalence relation, compatible with multiplication by a
generator on both sides, and a generator cancels against its inverse. -/
structure GroupPresentation where
  Gen : Type u
  Rel : Word Gen -> Word Gen -> Prop
  rel_refl : forall w, Rel w w
  rel_symm : forall {w1 w2}, Rel w1 w2 -> Rel w2 w1
  rel_trans : forall {w1 w2 w3}, Rel w1 w2 -> Rel w2 w3 -> Rel w1 w3
  rel_append_right :
    forall {w1 w2} (g : SignedGen Gen), Rel w1 w2 ->
      Rel (Word.appendGen w1 g) (Word.appendGen w2 g)
  rel_cons :
    forall {w1 w2} (g : SignedGen Gen), Rel w1 w2 -> Rel (g :: w1) (g :: w2)
  rel_cancel : forall g : SignedGen Gen, Rel [g, SignedGen.inv g] []

namespace GroupPresentation

variable (P : GroupPresentation.{u})

theorem rel_append_left (u : Word P.Gen) {v v' : Word P.Gen} (h : P.Rel v v') :
    P.Rel (u ++ v) (u ++ v') := by
  induction u with
  | nil => exact h
  | cons g u ih => exact P.rel_cons g ih

theorem rel_append_word {u u' : Word P.Gen} (h : P.Rel u u') (v : Word P.Gen) :
    P.Rel (u ++ v) (u' ++ v) := by
  induction v generalizing u u' with
  | nil => rw [List.append_nil, List.append_nil]; exact h
  | cons g v ih =>
      have := ih (P.rel_append_right g h)
      simpa [Word.appendGen] using this

/-- Multiplication of words respects the relation. -/
theorem rel_append {u u' v v' : Word P.Gen} (h : P.Rel u u') (k : P.Rel v v') :
    P.Rel (u ++ v) (u' ++ v') :=
  P.rel_trans (P.rel_append_word h v) (P.rel_append_left u' k)

theorem rel_append_inv (u : Word P.Gen) : P.Rel (u ++ Word.inv u) [] := by
  induction u with
  | nil => exact P.rel_refl _
  | cons g u ih =>
      have h : P.Rel ([g] ++ ((u ++ Word.inv u) ++ [SignedGen.inv g])) ([g] ++ ([] ++ [SignedGen.inv g])) :=
        P.rel_append_left [g] (P.rel_append_word ih _)
      refine P.rel_trans ?_ (P.rel_cancel g)
      simpa [Word.inv] using h

/-- Word inversion is involutive. -/
theorem word_inv_inv (u : Word P.Gen) : Word.inv (Word.inv u) = u := by
  have h : (fun g : SignedGen P.Gen => SignedGen.inv (SignedGen.inv g)) = fun g => g :=
    funext fun g => by cases g <;> rfl
  simp only [Word.inv, ← List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    h, List.map_id']

theorem rel_inv_append (u : Word P.Gen) : P.Rel (Word.inv u ++ u) [] := by
  have h := P.rel_append_inv (Word.inv u)
  rwa [P.word_inv_inv] at h

/-- Inversion of words respects the relation. -/
theorem rel_inv {u v : Word P.Gen} (h : P.Rel u v) : P.Rel (Word.inv u) (Word.inv v) := by
  have h₁ : P.Rel (Word.inv u) (Word.inv u ++ (v ++ Word.inv v)) := by
    simpa using P.rel_append_left (Word.inv u) (P.rel_symm (P.rel_append_inv v))
  have h₂ : P.Rel (Word.inv u ++ (v ++ Word.inv v)) (Word.inv v) := by
    have := P.rel_append_word
      (P.rel_trans (P.rel_append_left (Word.inv u) (P.rel_symm h)) (P.rel_inv_append u)) (Word.inv v)
    simpa using this
  exact P.rel_trans h₁ h₂

/-- `u x = v` in the group if and only if `x = u⁻¹ v`. -/
theorem rel_append_iff (u x v : Word P.Gen) :
    P.Rel (u ++ x) v ↔ P.Rel x (Word.inv u ++ v) := by
  constructor
  · intro h
    refine P.rel_trans ?_ (P.rel_append_left (Word.inv u) h)
    simpa using P.rel_append_word (P.rel_symm (P.rel_inv_append u)) x
  · intro h
    refine P.rel_trans (P.rel_append_left u h) ?_
    simpa using P.rel_append_word (P.rel_append_inv u) v

end GroupPresentation

/-- Cayley graph vertices as a quotient of words by the presentation relation. -/
noncomputable def CayleyVertex (P : GroupPresentation) : Type u :=
  Quot P.Rel

/-- Project a word to its Cayley vertex. -/
noncomputable def wordToVertex (P : GroupPresentation) (w : Word P.Gen) : CayleyVertex P :=
  Quot.mk _ w

/-- Two words have the same vertex if and only if they are related. -/
theorem wordToVertex_eq_iff (P : GroupPresentation) (u v : Word P.Gen) :
    wordToVertex P u = wordToVertex P v ↔ P.Rel u v :=
  ⟨fun h => Quotient.exact (s := ⟨P.Rel, P.rel_refl, P.rel_symm, P.rel_trans⟩) h,
    fun h => Quot.sound h⟩

/-- Right action of a signed generator on a Cayley vertex. -/
noncomputable def vertexMul (P : GroupPresentation) (v : CayleyVertex P) (g : SignedGen P.Gen) :
    CayleyVertex P :=
  Quot.lift
    (fun w => wordToVertex P (Word.appendGen w g))
    (by
      intro w1 w2 h
      exact Quot.sound (P.rel_append_right g h))
    v

/-! ## Adjacency and word paths -/

/-- Adjacency in the Cayley graph via a single generator. -/
noncomputable def Adjacent (P : GroupPresentation) (v w : CayleyVertex P) : Type u :=
  Sigma fun g : SignedGen P.Gen => Path (vertexMul P v g) w

/-- Right action of a word on a Cayley vertex. -/
noncomputable def wordAction (P : GroupPresentation) (v : CayleyVertex P) :
    Word P.Gen -> CayleyVertex P
  | [] => v
  | g :: rest => wordAction P (vertexMul P v g) rest

theorem wordAction_mk (P : GroupPresentation) (u w : Word P.Gen) :
    wordAction P (wordToVertex P u) w = wordToVertex P (u ++ w) := by
  induction w generalizing u with
  | nil => rw [List.append_nil]; rfl
  | cons g w ih =>
      refine (ih (Word.appendGen u g)).trans ?_
      rw [Word.appendGen, List.append_assoc]
      rfl

/-- Multiplying by a generator and then by its inverse gives the vertex back.  So every edge
of the Cayley graph can be followed in both directions. -/
theorem vertexMul_inv (P : GroupPresentation) (v : CayleyVertex P) (g : SignedGen P.Gen) :
    vertexMul P (vertexMul P v g) (SignedGen.inv g) = v := by
  induction v using Quot.ind with
  | _ w =>
    refine (wordToVertex_eq_iff P _ _).2 ?_
    simpa [Word.appendGen] using P.rel_append_left w (P.rel_cancel g)

/-! ## Path composition for word actions -/

/-- Compose two adjacent generator steps into a length-two word path. -/
noncomputable def composeAdjacentWord2 (P : GroupPresentation) {v w u : CayleyVertex P}
    (p : Adjacent P v w) (q : Adjacent P w u) :
    Path (wordAction P v [p.1, q.1]) u := by
  cases p with
  | mk g pg =>
    cases q with
    | mk h qg =>
      have step : Path (vertexMul P (vertexMul P v g) h) (vertexMul P w h) :=
        Path.congrArg (fun x => vertexMul P x h) pg
      have composed : Path (vertexMul P (vertexMul P v g) h) u :=
        Path.trans step qg
      simpa [wordAction] using composed

/-- Concatenating words corresponds to composing actions by `Path.trans`. -/
noncomputable def wordAction_append_path (P : GroupPresentation) (v : CayleyVertex P)
    (w1 w2 : Word P.Gen) :
    Path (wordAction P v (w1 ++ w2)) (wordAction P (wordAction P v w1) w2) :=
  match w1 with
  | [] =>
      by
        let p : Path (wordAction P v w2) (wordAction P v w2) := Path.refl (wordAction P v w2)
        simpa [wordAction] using (Path.trans (Path.symm p) p)
  | g :: rest =>
      by
        simpa [wordAction] using (wordAction_append_path P (vertexMul P v g) rest w2)

/-- Two words are equivalent if they give the same Cayley vertex. -/
noncomputable def WordPathEq (P : GroupPresentation) (w1 w2 : Word P.Gen) : Type u :=
  Path (wordToVertex P w1) (wordToVertex P w2)

/-- A relation witness induces a computational path between vertices. -/
noncomputable def rel_to_WordPathEq (P : GroupPresentation) {w1 w2 : Word P.Gen}
    (h : P.Rel w1 w2) : WordPathEq P w1 w2 :=
  Path.stepChain (Quot.sound h)

/-! ## Word path composition -/

/-- `Path.trans` composes word paths in the Cayley graph. -/
noncomputable def wordPathEq_trans (P : GroupPresentation) {w1 w2 w3 : Word P.Gen}
    (p : WordPathEq P w1 w2) (q : WordPathEq P w2 w3) : WordPathEq P w1 w3 :=
  Path.trans p q

/-! ## Rewrite-equivalence example -/

/-- Two syntactically different word paths are rewrite-equivalent. -/
noncomputable def wordPath_rweq_refl (P : GroupPresentation) (w : Word P.Gen) :
    RwEq
      (Path.trans (Path.refl (wordToVertex P w)) (Path.refl (wordToVertex P w)))
      (Path.refl (wordToVertex P w)) := by
  exact rweq_cmpA_refl_left (p := Path.refl (wordToVertex P w))

/-! ## Word metric and geodesics -/

theorem exists_least {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
      by_cases k : ∃ m, m < n ∧ p m
      · obtain ⟨m, hm, hp⟩ := k
        exact ih m hm hp
      · exact ⟨n, hn, fun m hm => Nat.le_of_not_lt fun hlt => k ⟨m, hlt, hm⟩⟩

/-- The length of a word.  The distance that the word covers in the Cayley graph can be
smaller: see `vertexMetric` and `wordDist`. -/
noncomputable def wordLength {Gen : Type u} (w : Word Gen) : Nat :=
  List.length w

theorem exists_word_action (P : GroupPresentation) (v w : CayleyVertex P) :
    ∃ n, ∃ x : Word P.Gen, x.length = n ∧ wordAction P v x = w := by
  induction v using Quot.ind with
  | _ u =>
    induction w using Quot.ind with
    | _ t =>
      refine ⟨_, Word.inv u ++ t, rfl, ?_⟩
      rw [show Quot.mk P.Rel u = wordToVertex P u from rfl, wordAction_mk]
      exact (wordToVertex_eq_iff P _ _).2 ((P.rel_append_iff _ _ _).2 (P.rel_refl _))

/-- **The word metric**: the least number of generators and inverses that lead from `v` to
`w` by multiplication on the right. -/
noncomputable def wordDist (P : GroupPresentation) (v w : CayleyVertex P) : Nat :=
  Classical.choose (exists_least (exists_word_action P v w))

theorem wordDist_spec (P : GroupPresentation) (v w : CayleyVertex P) :
    ∃ x : Word P.Gen, x.length = wordDist P v w ∧ wordAction P v x = w :=
  (Classical.choose_spec (exists_least (exists_word_action P v w))).1

theorem wordDist_le (P : GroupPresentation) {v w : CayleyVertex P} {x : Word P.Gen}
    (h : wordAction P v x = w) : wordDist P v w ≤ x.length :=
  (Classical.choose_spec (exists_least (exists_word_action P v w))).2 _ ⟨x, rfl, h⟩

/-- The word metric on vertices: the distance from the identity, which is the least length of
a word for the vertex (`vertexMetric_spec`, `vertexMetric_le`). -/
noncomputable def vertexMetric (P : GroupPresentation) (v : CayleyVertex P) : Nat :=
  wordDist P (wordToVertex P []) v

theorem vertexMetric_spec (P : GroupPresentation) (v : CayleyVertex P) :
    ∃ x : Word P.Gen, x.length = vertexMetric P v ∧ wordToVertex P x = v := by
  obtain ⟨x, hx, h⟩ := wordDist_spec P (wordToVertex P []) v
  rw [wordAction_mk] at h
  exact ⟨x, hx, h⟩

theorem vertexMetric_le (P : GroupPresentation) (w : Word P.Gen) :
    vertexMetric P (wordToVertex P w) ≤ w.length :=
  wordDist_le P (wordAction_mk P [] w)

/-- A bound for all words of a vertex is a bound for its distance from the identity. -/
theorem le_vertexMetric (P : GroupPresentation) {w : Word P.Gen} {n : Nat}
    (h : ∀ x, P.Rel w x → n ≤ x.length) : n ≤ vertexMetric P (wordToVertex P w) := by
  obtain ⟨x, hx, e⟩ := vertexMetric_spec P (wordToVertex P w)
  exact hx ▸ h x (P.rel_symm ((wordToVertex_eq_iff P _ _).1 e))

/-- `d(u, v) = |u⁻¹ v|`. -/
theorem wordDist_mk (P : GroupPresentation) (u v : Word P.Gen) :
    wordDist P (wordToVertex P u) (wordToVertex P v) =
      vertexMetric P (wordToVertex P (Word.inv u ++ v)) := by
  apply Nat.le_antisymm
  · obtain ⟨x, hx, h⟩ := vertexMetric_spec P (wordToVertex P (Word.inv u ++ v))
    rw [← hx]
    refine wordDist_le P ?_
    rw [wordAction_mk, wordToVertex_eq_iff, P.rel_append_iff]
    exact (wordToVertex_eq_iff P _ _).1 h
  · obtain ⟨x, hx, h⟩ := wordDist_spec P (wordToVertex P u) (wordToVertex P v)
    rw [← hx]
    rw [wordAction_mk, wordToVertex_eq_iff, P.rel_append_iff] at h
    rw [← (wordToVertex_eq_iff P _ _).2 h]
    exact vertexMetric_le P x

theorem wordDist_self (P : GroupPresentation) (v : CayleyVertex P) : wordDist P v v = 0 :=
  Nat.le_zero.1 (wordDist_le P (x := []) rfl)

/-- Vertices at distance zero are equal. -/
theorem eq_of_wordDist_eq_zero (P : GroupPresentation) {v w : CayleyVertex P}
    (h : wordDist P v w = 0) : v = w := by
  obtain ⟨x, hx, e⟩ := wordDist_spec P v w
  rw [h, List.length_eq_zero_iff] at hx
  subst hx
  exact e

theorem wordDist_comm (P : GroupPresentation) (v w : CayleyVertex P) :
    wordDist P v w = wordDist P w v := by
  have key : ∀ v w : CayleyVertex P, wordDist P v w ≤ wordDist P w v := by
    intro v w
    induction v using Quot.ind with
    | _ s =>
      obtain ⟨x, hx, e⟩ := wordDist_spec P w (Quot.mk P.Rel s)
      rw [← hx, ← e]
      have hl : (Word.inv x).length = x.length := by simp [Word.inv]
      rw [← hl]
      refine wordDist_le P ?_
      induction w using Quot.ind with
      | _ t =>
        rw [show Quot.mk P.Rel t = wordToVertex P t from rfl, wordAction_mk, wordAction_mk,
          wordToVertex_eq_iff]
        simpa using P.rel_append_left t (P.rel_append_inv x)
  exact Nat.le_antisymm (key v w) (key w v)

theorem wordDist_triangle (P : GroupPresentation) (v w z : CayleyVertex P) :
    wordDist P v z ≤ wordDist P v w + wordDist P w z := by
  obtain ⟨x, hx, e⟩ := wordDist_spec P v w
  obtain ⟨y, hy, e'⟩ := wordDist_spec P w z
  rw [← hx, ← hy, ← List.length_append]
  exact wordDist_le P ((wordAction_append_path P v x y).toEq.trans (e.symm ▸ e'))

/-- The word metric is invariant under multiplication on the left. -/
theorem wordDist_left (P : GroupPresentation) (t u v : Word P.Gen) :
    wordDist P (wordToVertex P (t ++ u)) (wordToVertex P (t ++ v)) =
      wordDist P (wordToVertex P u) (wordToVertex P v) := by
  rw [wordDist_mk, wordDist_mk]
  refine _root_.congrArg _ ((wordToVertex_eq_iff P _ _).2 ?_)
  rw [← P.rel_append_iff, ← List.append_assoc]
  have h := P.rel_symm ((P.rel_append_iff (t ++ u) (Word.inv (t ++ u) ++ (t ++ v)) (t ++ v)).2
    (P.rel_refl _))
  have h' := (P.rel_append_iff t (u ++ (Word.inv (t ++ u) ++ (t ++ v))) (t ++ v)).1
    (by simpa using P.rel_symm h)
  refine P.rel_trans (by simpa using h') ?_
  simpa using P.rel_append_word (P.rel_inv_append t) v

/-- A word is geodesic if no equivalent word is shorter. -/
noncomputable def Geodesic (P : GroupPresentation) (w : Word P.Gen) : Prop :=
  forall w', P.Rel w w' -> List.length w <= List.length w'

/-- A word is geodesic if and only if its length is the distance that it covers. -/
theorem geodesic_iff (P : GroupPresentation) (w : Word P.Gen) :
    Geodesic P w ↔ vertexMetric P (wordToVertex P w) = w.length := by
  constructor
  · exact fun h => Nat.le_antisymm (vertexMetric_le P w) (le_vertexMetric P h)
  · intro h w' hw
    rw [← h, (wordToVertex_eq_iff P _ _).2 hw]
    exact vertexMetric_le P w'

/-- Every vertex has a geodesic word. -/
theorem exists_geodesic (P : GroupPresentation) (v : CayleyVertex P) :
    ∃ w, Geodesic P w ∧ wordToVertex P w = v := by
  obtain ⟨w, hw, rfl⟩ := vertexMetric_spec P v
  exact ⟨w, (geodesic_iff P w).2 hw.symm, rfl⟩

/-- The word `g g⁻¹` is not geodesic. -/
theorem not_geodesic_cancel (P : GroupPresentation) (g : SignedGen P.Gen) :
    ¬ Geodesic P [g, SignedGen.inv g] := fun h =>
  absurd (h [] (P.rel_cancel g)) (by decide : ¬ 2 ≤ 0)

/-! ## The free abelian group -/

section FreeAbelian

variable {Gen : Type u} [DecidableEq Gen]

/-- The exponent sum of `a` in a word. -/
def exponent (a : Gen) : Word Gen → Int
  | [] => 0
  | .pos g :: w => (if g = a then 1 else 0) + exponent a w
  | .neg g :: w => (if g = a then -1 else 0) + exponent a w

theorem exponent_append (a : Gen) (u v : Word Gen) :
    exponent a (u ++ v) = exponent a u + exponent a v := by
  induction u with
  | nil => simp [exponent]
  | cons g u ih => cases g <;> simp [exponent, ih, Int.add_assoc]

variable (Gen) in
/-- The free abelian group on `Gen`: two words are equal if every generator has the same
exponent sum in both. -/
abbrev freeAbelian : GroupPresentation.{u} where
  Gen := Gen
  Rel u v := ∀ a, exponent a u = exponent a v
  rel_refl _ _ := rfl
  rel_symm h a := (h a).symm
  rel_trans h k a := (h a).trans (k a)
  rel_append_right g h a := by simp only [Word.appendGen, exponent_append, h a]
  rel_cons g h a := by cases g <;> simp only [exponent, h a]
  rel_cancel g a := by
    cases g <;> simp only [SignedGen.inv, exponent] <;> split <;> rfl

/-- The word `a ^ n`. -/
def powWord (a : Gen) (n : Int) : Word Gen :=
  if 0 ≤ n then List.replicate n.natAbs (.pos a) else List.replicate n.natAbs (.neg a)

omit [DecidableEq Gen] in
theorem powWord_length (a : Gen) (n : Int) : (powWord a n).length = n.natAbs := by
  unfold powWord; split <;> simp

theorem exponent_powWord (a b : Gen) (n : Int) :
    exponent b (powWord a n) = if a = b then n else 0 := by
  have hp : ∀ k : Nat, exponent b (List.replicate k (SignedGen.pos a)) =
      if a = b then (k : Int) else 0 := by
    intro k
    induction k with
    | zero => simp [exponent]
    | succ k ih =>
        rw [List.replicate_succ, exponent, ih]
        split <;> omega
  have hn : ∀ k : Nat, exponent b (List.replicate k (SignedGen.neg a)) =
      if a = b then -(k : Int) else 0 := by
    intro k
    induction k with
    | zero => simp [exponent]
    | succ k ih =>
        rw [List.replicate_succ, exponent, ih]
        split <;> omega
  unfold powWord
  split
  · rw [hp]; split <;> omega
  · rw [hn]; split <;> omega

end FreeAbelian

/-- In the free abelian group on one generator, which is `ℤ`, the word metric is the distance
of the exponents. -/
theorem freeAbelian_unit_dist (u v : Word Unit) :
    wordDist (freeAbelian Unit) (wordToVertex _ u) (wordToVertex _ v) =
      (exponent () u - exponent () v).natAbs := by
  have bound : ∀ x : Word Unit, (exponent () x).natAbs ≤ x.length := by
    intro x
    induction x with
    | nil => simp [exponent]
    | cons g x ih => cases g <;> simp only [exponent, List.length_cons, if_pos] <;> omega
  apply Nat.le_antisymm
  · have h := wordDist_le (freeAbelian Unit) (v := wordToVertex _ u) (w := wordToVertex _ v)
      (x := powWord () (exponent () v - exponent () u)) (by
        rw [wordAction_mk]
        refine (wordToVertex_eq_iff _ _ _).2 fun a => ?_
        rw [exponent_append, exponent_powWord, if_pos (Subsingleton.elim _ _)]
        show exponent () u + (exponent () v - exponent () u) = exponent () v
        omega)
    rw [powWord_length] at h
    omega
  · obtain ⟨x, hx, e⟩ := wordDist_spec (freeAbelian Unit) (wordToVertex _ u) (wordToVertex _ v)
    rw [wordAction_mk] at e
    have h : exponent () (u ++ x) = exponent () v := (wordToVertex_eq_iff _ _ _).1 e ()
    rw [exponent_append] at h
    have := bound x
    rw [← hx]
    omega

/-- In the free abelian group on two generators, which is `ℤ²`, the word metric is the sum of
the distances of the two exponents. -/
theorem freeAbelian_bool_dist (u v : Word Bool) :
    wordDist (freeAbelian Bool) (wordToVertex _ u) (wordToVertex _ v) =
      (exponent true u - exponent true v).natAbs +
        (exponent false u - exponent false v).natAbs := by
  have bound : ∀ x : Word Bool,
      (exponent true x).natAbs + (exponent false x).natAbs ≤ x.length := by
    intro x
    induction x with
    | nil => simp [exponent]
    | cons g x ih =>
        rcases g with g | g <;> cases g <;>
          simp only [exponent, List.length_cons, reduceCtorEq, ↓reduceIte] <;> omega
  apply Nat.le_antisymm
  · have h := wordDist_le (freeAbelian Bool) (v := wordToVertex _ u) (w := wordToVertex _ v)
      (x := powWord true (exponent true v - exponent true u) ++
        powWord false (exponent false v - exponent false u)) (by
        rw [wordAction_mk]
        refine (wordToVertex_eq_iff _ _ _).2 fun a => ?_
        rw [exponent_append, exponent_append, exponent_powWord, exponent_powWord]
        cases a <;> simp <;> omega)
    rw [List.length_append, powWord_length, powWord_length] at h
    omega
  · obtain ⟨x, hx, e⟩ := wordDist_spec (freeAbelian Bool) (wordToVertex _ u) (wordToVertex _ v)
    rw [wordAction_mk] at e
    have h : ∀ a, exponent a (u ++ x) = exponent a v := (wordToVertex_eq_iff _ _ _).1 e
    have h₁ := h true
    have h₂ := h false
    rw [exponent_append] at h₁ h₂
    have := bound x
    rw [← hx]
    omega

/-! ## Graph automorphisms -/

/-- Automorphisms of the Cayley graph as an unlabelled graph: bijections of the vertices that
preserve adjacency in both directions. -/
structure CayleyGraphAutomorphism (P : GroupPresentation) where
  toFun : CayleyVertex P -> CayleyVertex P
  invFun : CayleyVertex P -> CayleyVertex P
  left_inv : forall v, Path (invFun (toFun v)) v
  right_inv : forall v, Path (toFun (invFun v)) v
  adj_preserve : forall {v w}, Adjacent P v w -> Adjacent P (toFun v) (toFun w)
  adj_reflect : forall {v w}, Adjacent P (toFun v) (toFun w) -> Adjacent P v w

namespace CayleyGraphAutomorphism

/-- Identity automorphism of a Cayley graph. -/
noncomputable def id (P : GroupPresentation) : CayleyGraphAutomorphism P where
  toFun := fun v => v
  invFun := fun v => v
  left_inv := fun v =>
    let p : Path v v := Path.refl v
    Path.trans (Path.symm p) p
  right_inv := fun v =>
    let p : Path v v := Path.refl v
    Path.trans (Path.symm p) p
  adj_preserve := fun h => h
  adj_reflect := fun h => h

end CayleyGraphAutomorphism

/-! ## Deeper properties of Cayley graphs -/

/-- SignedGen inversion is involutive. -/
theorem SignedGen.inv_inv {Gen : Type u} (g : SignedGen Gen) :
    SignedGen.inv (SignedGen.inv g) = g := by
  cases g <;> rfl

/-- Word inversion is involutive. -/
theorem Word.inv_inv {Gen : Type u} (w : Word Gen) :
    Word.inv (Word.inv w) = w := by
  simp [Word.inv, List.map_reverse, List.reverse_reverse, List.map_map]
  induction w with
  | nil => rfl
  | cons g rest ih =>
    simp [SignedGen.inv_inv, ih]

/-- Word inversion reverses length. -/
theorem Word.length_inv {Gen : Type u} (w : Word Gen) :
    (Word.inv w).length = w.length := by
  simp [Word.inv]

/-- The identity automorphism composed with itself is the identity. -/
theorem CayleyGraphAutomorphism.id_comp_id (P : GroupPresentation) :
    ∀ v, (CayleyGraphAutomorphism.id P).toFun ((CayleyGraphAutomorphism.id P).toFun v) = v := by
  intro v; rfl

/-- Word action of the empty word is the identity. -/
theorem wordAction_nil (P : GroupPresentation) (v : CayleyVertex P) :
    wordAction P v [] = v := by
  rfl




/-- The length of a word is not negative, like any natural number. -/
theorem wordLength_nonneg {Gen : Type u} (w : Word Gen) :
    0 ≤ wordLength w :=
  Nat.zero_le _

/-- WordPathEq is reflexive. -/
noncomputable def WordPathEq.refl (P : GroupPresentation) (w : Word P.Gen) :
    WordPathEq P w w := by
  let p : WordPathEq P w w := Path.refl (wordToVertex P w)
  exact Path.trans (Path.symm p) p

/-- WordPathEq is symmetric. -/
noncomputable def WordPathEq.symm (P : GroupPresentation) {w₁ w₂ : Word P.Gen}
    (h : WordPathEq P w₁ w₂) : WordPathEq P w₂ w₁ :=
  Path.symm h

/-- WordPathEq is transitive. -/
noncomputable def WordPathEq.trans (P : GroupPresentation) {w₁ w₂ w₃ : Word P.Gen}
    (h₁ : WordPathEq P w₁ w₂) (h₂ : WordPathEq P w₂ w₃) :
    WordPathEq P w₁ w₃ :=
  Path.trans h₁ h₂

/-! ## Former names -/

@[deprecated wordLength (since := "2026-12-23"), reducible]
alias wordMetric := wordLength
@[deprecated wordLength_nonneg (since := "2026-12-23")]
alias wordMetric_nonneg := wordLength_nonneg

end CayleyGraphPaths
end Algebra
end Path
end ComputationalPaths
