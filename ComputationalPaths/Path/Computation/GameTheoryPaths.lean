/-
# Game Theory via Computational Paths

Strategies, Nash equilibrium, payoff functions, best response,
zero-sum games, dominance, Pareto optimality, maps of games that keep the
payoffs, mixed strategies and symmetric games.

## References

- Osborne & Rubinstein, "A Course in Game Theory"
- Nash, "Non-Cooperative Games"
-/

import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Computation
namespace GameTheoryPaths

universe u v

open ComputationalPaths.Path

/-! ## Players and Strategies -/

/-- A strategic form game with player types and strategy/payoff. -/
structure Game (S1 S2 : Type u) where
  payoff1 : S1 → S2 → Int
  payoff2 : S1 → S2 → Int

/-- A strategy profile is a pair of strategies. -/
structure Profile (S1 S2 : Type u) where
  s1 : S1
  s2 : S2

/-- Payoff for player 1 at a profile. -/
noncomputable def payoff1_at {S1 S2 : Type u} (g : Game S1 S2) (p : Profile S1 S2) : Int :=
  g.payoff1 p.s1 p.s2

/-- Payoff for player 2 at a profile. -/
noncomputable def payoff2_at {S1 S2 : Type u} (g : Game S1 S2) (p : Profile S1 S2) : Int :=
  g.payoff2 p.s1 p.s2

/-- Equal profiles yield equal payoffs (player 1). -/
theorem payoff1_eq_of_profile_eq {S1 S2 : Type u} (g : Game S1 S2)
    {p q : Profile S1 S2} (h : p = q) : payoff1_at g p = payoff1_at g q := by
  subst h; rfl

/-- Equal profiles yield equal payoffs (player 2). -/
theorem payoff2_eq_of_profile_eq {S1 S2 : Type u} (g : Game S1 S2)
    {p q : Profile S1 S2} (h : p = q) : payoff2_at g p = payoff2_at g q := by
  subst h; rfl

/-- Path between profiles induces path between payoffs. -/
noncomputable def payoff1_path {S1 S2 : Type u} (g : Game S1 S2)
    {p q : Profile S1 S2} (h : p = q) :
    Path (payoff1_at g p) (payoff1_at g q) :=
  Path.congrArg (payoff1_at g) (Path.mk [Step.mk _ _ h] h)

/-- Path between profiles induces path between payoffs (player 2). -/
noncomputable def payoff2_path {S1 S2 : Type u} (g : Game S1 S2)
    {p q : Profile S1 S2} (h : p = q) :
    Path (payoff2_at g p) (payoff2_at g q) :=
  Path.congrArg (payoff2_at g) (Path.mk [Step.mk _ _ h] h)

/-! ## Zero-Sum Games -/

/-- A zero-sum game: payoffs sum to zero. -/
structure ZeroSumGame (S1 S2 : Type u) extends Game S1 S2 where
  zerosum : ∀ s1 s2, payoff1 s1 s2 + payoff2 s1 s2 = 0

/-- In a zero-sum game, player 2's payoff is the negation of player 1's. -/
theorem zerosum_neg {S1 S2 : Type u} (g : ZeroSumGame S1 S2)
    (s1 : S1) (s2 : S2) : g.payoff2 s1 s2 = -g.payoff1 s1 s2 := by
  have h := g.zerosum s1 s2
  omega

/-- Path witnessing zero-sum negation. -/
noncomputable def zerosum_neg_path {S1 S2 : Type u} (g : ZeroSumGame S1 S2)
    (s1 : S1) (s2 : S2) : Path (g.payoff2 s1 s2) (-g.payoff1 s1 s2) :=
  Path.mk [Step.mk _ _ (zerosum_neg g s1 s2)] (zerosum_neg g s1 s2)

/-- Zero-sum property is preserved under profile equality. -/
theorem zerosum_profile_eq {S1 S2 : Type u} (g : ZeroSumGame S1 S2)
    (p : Profile S1 S2) :
    payoff1_at g.toGame p + payoff2_at g.toGame p = 0 :=
  g.zerosum p.s1 p.s2

/-! ## Best Response -/

/-- Player 1's best response: no other strategy yields higher payoff. -/
noncomputable def IsBestResponse1 {S1 S2 : Type u} (g : Game S1 S2)
    (s1 : S1) (s2 : S2) : Prop :=
  ∀ s1' : S1, g.payoff1 s1 s2 ≥ g.payoff1 s1' s2

/-- Player 2's best response. -/
noncomputable def IsBestResponse2 {S1 S2 : Type u} (g : Game S1 S2)
    (s1 : S1) (s2 : S2) : Prop :=
  ∀ s2' : S2, g.payoff2 s1 s2 ≥ g.payoff2 s1 s2'

/-- Best response is reflexive (self is at least as good as self). -/
theorem best_response1_self {S1 S2 : Type u} (g : Game S1 S2)
    (s1 : S1) (s2 : S2) : g.payoff1 s1 s2 ≥ g.payoff1 s1 s2 :=
  by
    simp

theorem best_response2_self {S1 S2 : Type u} (g : Game S1 S2)
    (s1 : S1) (s2 : S2) : g.payoff2 s1 s2 ≥ g.payoff2 s1 s2 :=
  by
    simp

/-! ## Nash Equilibrium -/

/-- A Nash equilibrium: both strategies are best responses. -/
noncomputable def IsNashEquilibrium {S1 S2 : Type u} (g : Game S1 S2)
    (p : Profile S1 S2) : Prop :=
  IsBestResponse1 g p.s1 p.s2 ∧ IsBestResponse2 g p.s1 p.s2

/-- Equal profiles preserve Nash equilibrium. -/
theorem nash_eq_of_profile_eq {S1 S2 : Type u} (g : Game S1 S2)
    {p q : Profile S1 S2} (h : p = q) (hn : IsNashEquilibrium g p) :
    IsNashEquilibrium g q := by
  subst h; exact hn

/-- Transport of Nash equilibrium along a profile path. -/
noncomputable def nash_transport {S1 S2 : Type u} (g : Game S1 S2)
    {p q : Profile S1 S2} (h : p = q) :
    IsNashEquilibrium g p → IsNashEquilibrium g q :=
  Path.transport (D := fun pr => IsNashEquilibrium g pr) (Path.mk [Step.mk _ _ h] h)

/-- Path between Nash equilibrium proofs (proof irrelevance). -/
theorem nash_Subsingleton.elim {S1 S2 : Type u} (g : Game S1 S2)
    (p : Profile S1 S2) (h1 h2 : IsNashEquilibrium g p) :
    h1 = h2 := by
  exact Subsingleton.elim h1 h2

/-! ## Dominant Strategies -/

/-- A strategy s1 is dominant for player 1. -/
noncomputable def IsDominant1 {S1 S2 : Type u} (g : Game S1 S2) (s1 : S1) : Prop :=
  ∀ s2 : S2, IsBestResponse1 g s1 s2

/-- A strategy s2 is dominant for player 2. -/
noncomputable def IsDominant2 {S1 S2 : Type u} (g : Game S1 S2) (s2 : S2) : Prop :=
  ∀ s1 : S1, IsBestResponse2 g s1 s2

/-- Dominant strategy pair forms Nash equilibrium. -/
theorem dominant_is_nash {S1 S2 : Type u} (g : Game S1 S2)
    (s1 : S1) (s2 : S2)
    (h1 : IsDominant1 g s1) (h2 : IsDominant2 g s2) :
    IsNashEquilibrium g ⟨s1, s2⟩ :=
  ⟨h1 s2, h2 s1⟩

/-- Equal games preserve dominant strategies. -/
theorem dominant1_eq_game {S1 S2 : Type u} {g1 g2 : Game S1 S2}
    (hg : g1 = g2) (s1 : S1) (h : IsDominant1 g1 s1) :
    IsDominant1 g2 s1 := by
  subst hg; exact h

/-! ## Pareto Optimality -/

/-- `q` Pareto improves `p`: no payoff is lower at `q`, and at least one is higher. -/
noncomputable def ParetoImproves {S1 S2 : Type u} (g : Game S1 S2)
    (p q : Profile S1 S2) : Prop :=
  payoff1_at g q ≥ payoff1_at g p ∧
  payoff2_at g q ≥ payoff2_at g p ∧
  (payoff1_at g q > payoff1_at g p ∨ payoff2_at g q > payoff2_at g p)

/-- Pareto improvement is irreflexive. -/
theorem pareto_irrefl {S1 S2 : Type u} (g : Game S1 S2)
    (p : Profile S1 S2) : ¬ParetoImproves g p p := by
  intro ⟨_, _, h3⟩
  cases h3 with
  | inl h => exact (Int.lt_irrefl (payoff1_at g p)) h
  | inr h => exact (Int.lt_irrefl (payoff2_at g p)) h

/-- A profile is Pareto optimal if no profile Pareto improves it. -/
noncomputable def IsParetoOptimal {S1 S2 : Type u} (g : Game S1 S2)
    (p : Profile S1 S2) : Prop :=
  ∀ q : Profile S1 S2, ¬ParetoImproves g p q

/-- Equal profiles preserve Pareto optimality. -/
theorem pareto_eq {S1 S2 : Type u} (g : Game S1 S2)
    {p q : Profile S1 S2} (h : p = q)
    (hp : IsParetoOptimal g p) : IsParetoOptimal g q := by
  subst h; exact hp

/-! ## Game Morphisms and Paths -/

/-- A morphism between games: maps of the strategies of each player that keep both
payoffs. -/
structure GameMorphism (S1 S2 T1 T2 : Type u)
    (g : Game S1 S2) (h : Game T1 T2) where
  mapS1 : S1 → T1
  mapS2 : S2 → T2
  payoff1_eq : ∀ s1 s2, h.payoff1 (mapS1 s1) (mapS2 s2) = g.payoff1 s1 s2
  payoff2_eq : ∀ s1 s2, h.payoff2 (mapS1 s1) (mapS2 s2) = g.payoff2 s1 s2

/-- Identity game morphism. -/
noncomputable def GameMorphism.id {S1 S2 : Type u} (g : Game S1 S2) :
    GameMorphism S1 S2 S1 S2 g g where
  mapS1 := fun x => x
  mapS2 := fun x => x
  payoff1_eq := fun _ _ => rfl
  payoff2_eq := fun _ _ => rfl

/-- Identity morphism maps profiles identically. -/
theorem game_morph_id_profile {S1 S2 : Type u} (g : Game S1 S2)
    (p : Profile S1 S2) :
    Profile.mk ((GameMorphism.id g).mapS1 p.s1) ((GameMorphism.id g).mapS2 p.s2) = p := by
  simp [GameMorphism.id]

/-- Composition of game morphisms. -/
noncomputable def GameMorphism.comp {S1 S2 T1 T2 U1 U2 : Type u}
    {g : Game S1 S2} {h : Game T1 T2} {k : Game U1 U2}
    (f2 : GameMorphism T1 T2 U1 U2 h k)
    (f1 : GameMorphism S1 S2 T1 T2 g h) :
    GameMorphism S1 S2 U1 U2 g k where
  mapS1 := f2.mapS1 ∘ f1.mapS1
  mapS2 := f2.mapS2 ∘ f1.mapS2
  payoff1_eq := fun s1 s2 => (f2.payoff1_eq _ _).trans (f1.payoff1_eq s1 s2)
  payoff2_eq := fun s1 s2 => (f2.payoff2_eq _ _).trans (f1.payoff2_eq s1 s2)

/-- Morphism maps profiles. -/
noncomputable def GameMorphism.mapProfile {S1 S2 T1 T2 : Type u}
    {g : Game S1 S2} {h : Game T1 T2}
    (f : GameMorphism S1 S2 T1 T2 g h) (p : Profile S1 S2) : Profile T1 T2 :=
  ⟨f.mapS1 p.s1, f.mapS2 p.s2⟩

/-- Identity morphism preserves profiles. -/
theorem morph_id_profile {S1 S2 : Type u} (g : Game S1 S2)
    (p : Profile S1 S2) :
    (GameMorphism.id g).mapProfile p = p := by
  simp [GameMorphism.id, GameMorphism.mapProfile]

/-- A profile whose image under a morphism is a Nash equilibrium is one itself. -/
theorem GameMorphism.nash_of_map {S1 S2 T1 T2 : Type u} {g : Game S1 S2} {h : Game T1 T2}
    (f : GameMorphism S1 S2 T1 T2 g h) (p : Profile S1 S2)
    (hn : IsNashEquilibrium h (f.mapProfile p)) : IsNashEquilibrium g p := by
  constructor
  · intro s1'
    rw [← f.payoff1_eq, ← f.payoff1_eq]
    exact hn.1 (f.mapS1 s1')
  · intro s2'
    rw [← f.payoff2_eq, ← f.payoff2_eq]
    exact hn.2 (f.mapS2 s2')

/-- Games with one strategy each and different payoffs have no morphism between them. -/
theorem no_morphism_of_payoff_ne {g h : Game PUnit.{u + 1} PUnit.{u + 1}}
    (hne : g.payoff1 ⟨⟩ ⟨⟩ ≠ h.payoff1 ⟨⟩ ⟨⟩) :
    ¬ Nonempty (GameMorphism PUnit PUnit PUnit PUnit g h) :=
  fun ⟨f⟩ => hne (f.payoff1_eq ⟨⟩ ⟨⟩).symm

/-! ## Game Equivalences as Paths -/

/-- Path between games induced by equality. -/
noncomputable def gamePath {S1 S2 : Type u} {g1 g2 : Game S1 S2} (h : g1 = g2) :
    Path g1 g2 :=
  Path.mk [Step.mk _ _ h] h

/-- Transport of profiles along game path. -/
noncomputable def profileTransport {S1 S2 : Type u}
    {p1 p2 : Profile S1 S2} (h : p1 = p2)
    (P : Profile S1 S2 → Type v) (x : P p1) : P p2 :=
  Path.transport (Path.mk [Step.mk _ _ h] h) x

/-- Profile transport along refl is identity. -/
theorem profile_transport_refl {S1 S2 : Type u}
    (p : Profile S1 S2) (P : Profile S1 S2 → Type v) (x : P p) :
    profileTransport rfl P x = x := rfl

/-- Symmetry of game paths. -/
theorem game_path_symm {S1 S2 : Type u} {g1 g2 : Game S1 S2} (h : g1 = g2) :
    Path.symm (gamePath h) = gamePath h.symm := by
  subst h; rfl

/-- Transitivity of game paths: underlying proofs agree. -/
theorem game_path_trans_proof {S1 S2 : Type u}
    {g1 g2 g3 : Game S1 S2} (h1 : g1 = g2) (h2 : g2 = g3) :
    (Path.trans (gamePath h1) (gamePath h2)).proof = (h1.trans h2) := by
  subst h1; subst h2; rfl

/-! ## Mixed Strategies -/

/-- A mixed strategy: a probability distribution with finite support and rational weights,
given by a list of weights and strategies.  The weights aren't negative and add up to 1.
Different lists can describe the same distribution. -/
structure MixedStrategy (S : Type u) where
  support : List (Rat × S)
  nonneg : ∀ w ∈ support, 0 ≤ w.1
  sum_one : (support.map Prod.fst).sum = 1

/-- Pure strategy as a mixed strategy with weight 1. -/
noncomputable def pureToMixed {S : Type u} (s : S) : MixedStrategy S :=
  ⟨[(1, s)], by simp; decide, by simp [Rat.add_zero]⟩

/-- Each of two strategies with probability one half. -/
noncomputable def evenMix {S : Type u} (s t : S) : MixedStrategy S :=
  ⟨[(1 / 2, s), (1 / 2, t)], by simp; decide +kernel, by simp; decide +kernel⟩

/-- The empty list isn't a mixed strategy. -/
theorem MixedStrategy.support_ne_nil {S : Type u} (m : MixedStrategy S) :
    m.support ≠ [] := by
  intro h
  have hs := m.sum_one
  rw [h] at hs
  have h01 : (0 : Rat) ≠ 1 := by decide
  exact h01 hs

/-- Two pure strategies are equal iff their underlying strategies are. -/
theorem pureToMixed_eq {S : Type u} {s1 s2 : S} :
    pureToMixed s1 = pureToMixed s2 ↔ s1 = s2 := by
  constructor
  · intro h; simp [pureToMixed] at h; exact h
  · intro h; subst h; rfl

/-- Path from pure strategy equality. -/
noncomputable def pureStrategyPath {S : Type u} {s1 s2 : S} (h : s1 = s2) :
    Path (pureToMixed s1) (pureToMixed s2) :=
  Path.congrArg pureToMixed (Path.mk [Step.mk _ _ h] h)

/-! ## Utility and CongrArg -/

/-- Utility function type. -/
noncomputable def Utility (S1 S2 : Type u) := S1 → S2 → Int

/-- CongrArg for utility through strategy path. -/
theorem utility_congrArg {S1 S2 : Type u}
    (u : Utility S1 S2) {s1 s1' : S1} (h : s1 = s1') (s2 : S2) :
    u s1 s2 = u s1' s2 := by subst h; rfl

/-- Path from utility congruence. -/
noncomputable def utility_path {S1 S2 : Type u}
    (u : Utility S1 S2) {s1 s1' : S1} (h : s1 = s1') (s2 : S2) :
    Path (u s1 s2) (u s1' s2) :=
  Path.mk [Step.mk _ _ (utility_congrArg u h s2)] (utility_congrArg u h s2)

/-- Utility path composition: underlying proofs agree. -/
theorem utility_path_trans_proof {S1 S2 : Type u}
    (u : Utility S1 S2) {s1 s2 s3 : S1} (h1 : s1 = s2) (h2 : s2 = s3) (t : S2) :
    (Path.trans (utility_path u h1 t) (utility_path u h2 t)).proof =
    (utility_path u (h1.trans h2) t).proof := by
  subst h1; subst h2; rfl

/-! ## Symmetric Games -/

/-- A game is symmetric if swapping players preserves structure. -/
noncomputable def IsSymmetric {S : Type u} (g : Game S S) : Prop :=
  ∀ s1 s2, g.payoff1 s1 s2 = g.payoff2 s2 s1

/-- In a symmetric game, swap yields same payoff path. -/
noncomputable def symmetric_payoff_path {S : Type u} (g : Game S S)
    (hsym : IsSymmetric g) (s1 s2 : S) :
    Path (g.payoff1 s1 s2) (g.payoff2 s2 s1) :=
  Path.mk [Step.mk _ _ (hsym s1 s2)] (hsym s1 s2)

/-- In a symmetric game, exchanging the strategies of a Nash equilibrium gives a Nash
equilibrium. -/
theorem symmetric_nash_br {S : Type u} (g : Game S S)
    (hsym : IsSymmetric g) (s1 s2 : S)
    (hn : IsNashEquilibrium g ⟨s1, s2⟩) :
    IsNashEquilibrium g ⟨s2, s1⟩ := by
  constructor
  · intro s1'
    show g.payoff1 s2 s1 ≥ g.payoff1 s1' s1
    rw [hsym, hsym]
    exact hn.2 s1'
  · intro s2'
    show g.payoff2 s2 s1 ≥ g.payoff2 s2 s2'
    rw [← hsym, ← hsym]
    exact hn.1 s2'

end GameTheoryPaths
end Computation
end Path
end ComputationalPaths
