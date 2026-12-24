/-
  Omega-complete orders via computational paths.

  Partial orders with a bottom element and suprema of directed families, where
  antisymmetry and the preservation of suprema are given as paths. A directed
  set here is a family indexed by the naturals, so these are omega-complete
  orders, and compactness is tested on countable families only.

  Proved: suprema are unique; Scott-continuous maps compose; a Scott-continuous
  endomap has a least fixed point, the supremum of its iterates from bottom;
  embedding-projection pairs compose. Also defined: compact elements, algebraic
  domains, the pointwise order on functions, retracts, lower and upper sets.
  The example is the map `S ↦ {0} ∪ (S + 2)` on sets of naturals, whose least
  fixed point is the set of even numbers.
-/

import ComputationalPaths.Path.Basic

/-!
# Omega-complete partial orders

`CPO` is a partial order with bottom and suprema of directed families indexed by `Nat`,
with antisymmetry given as a path.

- Suprema are unique (`sup_unique`) and `ScottCont` maps compose (`scott_comp`).
- Kleene's construction: `fixed_point_path` and `lfp_least`.
- Embedding-projection pairs compose (`ep_comp`).
- Example: the least fixed point of `addTwo` on sets of naturals is the set of even
  numbers (`addTwoLfp_even`).
-/

namespace ComputationalPaths

open Path

namespace DomainTheoryDeep

universe u v w

-- ============================================================
-- SECTION 1: Partial Orders and CPOs
-- ============================================================

/-- A partial order witness as a computational path -/
structure LePath (A : Type u) where
  le : A → A → Prop
  refl_le : ∀ a, le a a
  trans_le : ∀ a b c, le a b → le b c → le a c
  antisym : ∀ a b, le a b → le b a → Path a b

/-- Bottom element witness -/
structure HasBot (A : Type u) (ord : LePath A) where
  bot : A
  bot_le : ∀ a, ord.le bot a

/-- A directed set, given as a family indexed by the naturals. -/
structure Directed (A : Type u) (ord : LePath A) where
  carrier : Nat → A
  /-- A designated element witnessing non-emptiness of the directed set. -/
  witness : A
  /-- Non-emptiness: the directed set is inhabited, witnessed at base index `0`
      — a genuine `A`-valued computational path (replacing the `True`
      placeholder). -/
  nonempty : Path witness (carrier 0)
  directed : ∀ i j, Sigma fun (k : Nat) =>
    PLift (ord.le (carrier i) (carrier k) ∧ ord.le (carrier j) (carrier k))

/-- Supremum witness -/
structure Supremum (A : Type u) (ord : LePath A) (d : Directed A ord) where
  sup : A
  upper : ∀ i, ord.le (d.carrier i) sup
  least : ∀ u, (∀ i, ord.le (d.carrier i) u) → ord.le sup u

/-- A CPO: partial order with bottom and suprema of directed families
(an omega-complete order). -/
structure CPO (A : Type u) where
  ord : LePath A
  bottom : HasBot A ord
  dirSup : ∀ d : Directed A ord, Supremum A ord d

-- ============================================================
-- SECTION 2: Monotone and Scott-Continuous Functions
-- ============================================================

/-- A monotone function between CPOs -/
structure MonoFun {A : Type u} {B : Type v} (cA : CPO A) (cB : CPO B) (f : A → B) : Prop where
  mono : ∀ a b, cA.ord.le a b → cB.ord.le (f a) (f b)

/-- Image of a directed set under a monotone function -/
noncomputable def imageDirected {A : Type u} {B : Type v} (cA : CPO A) (cB : CPO B)
    (f : A → B) (mf : MonoFun cA cB f) (d : Directed A cA.ord) : Directed B cB.ord where
  carrier := fun i => f (d.carrier i)
  witness := f (d.carrier 0)
  nonempty := Path.refl _
  directed := fun i j =>
    let ⟨k, ⟨hik, hjk⟩⟩ := d.directed i j
    ⟨k, ⟨mf.mono _ _ hik, mf.mono _ _ hjk⟩⟩

/-- Scott-continuity: preserves directed suprema -/
structure ScottCont {A : Type u} {B : Type v} (cA : CPO A) (cB : CPO B) (f : A → B) where
  mono : MonoFun cA cB f
  preserve_sup : ∀ (d : Directed A cA.ord),
    Path (f (cA.dirSup d).sup) (cB.dirSup (imageDirected cA cB f mono d)).sup

-- ============================================================
-- SECTION 3: Uniqueness of bottom and suprema
-- ============================================================

/-- Bottom is unique up to path -/
noncomputable def bot_unique {A : Type u} (cpo : CPO A) (b1 b2 : A)
    (hb1 : ∀ a, cpo.ord.le b1 a) (hb2 : ∀ a, cpo.ord.le b2 a) :
    Path b1 b2 :=
  cpo.ord.antisym b1 b2 (hb1 b2) (hb2 b1)

/-- Supremum is unique up to path -/
noncomputable def sup_unique {A : Type u} (cpo : CPO A) (d : Directed A cpo.ord)
    (s1 s2 : A)
    (h1_upper : ∀ i, cpo.ord.le (d.carrier i) s1)
    (h1_least : ∀ u, (∀ i, cpo.ord.le (d.carrier i) u) → cpo.ord.le s1 u)
    (h2_upper : ∀ i, cpo.ord.le (d.carrier i) s2)
    (h2_least : ∀ u, (∀ i, cpo.ord.le (d.carrier i) u) → cpo.ord.le s2 u) :
    Path s1 s2 :=
  cpo.ord.antisym s1 s2 (h1_least s2 h2_upper) (h2_least s1 h1_upper)

-- ============================================================
-- SECTION 4: Ascending Chains and Kleene Fixed Point
-- ============================================================

/-- An ascending chain (omega-chain) in a CPO -/
structure Chain (A : Type u) (cpo : CPO A) where
  elem : Nat → A
  ascending : ∀ n, cpo.ord.le (elem n) (elem (n + 1))

/-- Ascending chains are monotone in index -/
theorem chain_le_of_le {A : Type u} (cpo : CPO A) (c : Chain A cpo)
    (m n : Nat) (h : m ≤ n) : cpo.ord.le (c.elem m) (c.elem n) := by
  induction h with
  | refl => exact cpo.ord.refl_le _
  | step h ih => exact cpo.ord.trans_le _ _ _ ih (c.ascending _)

/-- Convert a chain to a directed set -/
noncomputable def chainToDirected {A : Type u} (cpo : CPO A) (c : Chain A cpo) : Directed A cpo.ord where
  carrier := c.elem
  witness := c.elem 0
  nonempty := Path.refl _
  directed := fun i j =>
    ⟨i + j, ⟨chain_le_of_le cpo c i (i + j) (Nat.le_add_right i j),
             chain_le_of_le cpo c j (i + j) (Nat.le_add_left j i)⟩⟩

/-- Chain supremum witness -/
noncomputable def chain_sup {A : Type u} (cpo : CPO A) (c : Chain A cpo) : A :=
  (cpo.dirSup (chainToDirected cpo c)).sup

/-- Chain elements are below sup -/
theorem chain_elem_le_sup {A : Type u} (cpo : CPO A) (c : Chain A cpo) (i : Nat) :
    cpo.ord.le (c.elem i) (chain_sup cpo c) :=
  (cpo.dirSup (chainToDirected cpo c)).upper i

/-- Kleene iteration: f^n(⊥) -/
noncomputable def kleeneIter {A : Type u} (cpo : CPO A) (f : A → A) : Nat → A
  | 0 => cpo.bottom.bot
  | n + 1 => f (kleeneIter cpo f n)

/-- Kleene chain is ascending for monotone f -/
theorem kleene_ascending {A : Type u} (cpo : CPO A) (f : A → A)
    (mf : MonoFun cpo cpo f) : ∀ n, cpo.ord.le (kleeneIter cpo f n) (kleeneIter cpo f (n + 1)) := by
  intro n
  induction n with
  | zero => exact cpo.bottom.bot_le _
  | succ n ih => exact mf.mono _ _ ih

/-- The Kleene chain as a Chain structure -/
noncomputable def kleeneChain {A : Type u} (cpo : CPO A) (f : A → A)
    (mf : MonoFun cpo cpo f) : Chain A cpo where
  elem := kleeneIter cpo f
  ascending := kleene_ascending cpo f mf

/-- Kleene chain as directed set -/
noncomputable def kleeneDirected {A : Type u} (cpo : CPO A) (f : A → A)
    (mf : MonoFun cpo cpo f) : Directed A cpo.ord :=
  chainToDirected cpo (kleeneChain cpo f mf)

/-- Fixed point path - Scott-continuous f has lfp -/
noncomputable def fixed_point_path {A : Type u} (cpo : CPO A) (f : A → A)
    (sf : ScottCont cpo cpo f) :
    Path (f (cpo.dirSup (kleeneDirected cpo f sf.mono)).sup)
         (cpo.dirSup (kleeneDirected cpo f sf.mono)).sup := by
  let d := kleeneDirected cpo f sf.mono
  let imgDir := imageDirected cpo cpo f sf.mono d
  -- Scott continuity gives Path (f s) supImg
  have pfs := sf.preserve_sup d
  -- Show supImg and s are equal via antisymmetry
  have h_img_le_s : ∀ i, cpo.ord.le (imgDir.carrier i) (cpo.dirSup d).sup := by
    intro i; exact (cpo.dirSup d).upper (i + 1)
  have h_s_le_supImg : cpo.ord.le (cpo.dirSup d).sup (cpo.dirSup imgDir).sup := by
    apply (cpo.dirSup d).least
    intro i
    match i with
    | 0 => exact cpo.ord.trans_le _ _ _ (cpo.bottom.bot_le _) ((cpo.dirSup imgDir).upper 0)
    | n + 1 => exact (cpo.dirSup imgDir).upper n
  have h_supImg_le_s : cpo.ord.le (cpo.dirSup imgDir).sup (cpo.dirSup d).sup :=
    (cpo.dirSup imgDir).least _ h_img_le_s
  exact Path.trans pfs (cpo.ord.antisym _ _ h_supImg_le_s h_s_le_supImg)

/-- Pre-fixed point: f(x) ≤ x implies all iterates ≤ x -/
theorem prefixed_above_bot {A : Type u} (cpo : CPO A) (f : A → A)
    (mf : MonoFun cpo cpo f) (x : A) (hfx : cpo.ord.le (f x) x) :
    ∀ n, cpo.ord.le (kleeneIter cpo f n) x := by
  intro n
  induction n with
  | zero => exact cpo.bottom.bot_le x
  | succ n ih => exact cpo.ord.trans_le _ _ _ (mf.mono _ _ ih) hfx

/-- Least fixed point is below any pre-fixed point -/
theorem lfp_least {A : Type u} (cpo : CPO A) (f : A → A)
    (mf : MonoFun cpo cpo f) (x : A) (hfx : cpo.ord.le (f x) x) :
    cpo.ord.le (cpo.dirSup (kleeneDirected cpo f mf)).sup x :=
  (cpo.dirSup (kleeneDirected cpo f mf)).least x (prefixed_above_bot cpo f mf x hfx)

-- ============================================================
-- SECTION 5: Composition of monotone and Scott-continuous maps
-- ============================================================

/-- Composition of monotone functions is monotone -/
theorem mono_comp {A : Type u} {B : Type v} {C : Type w}
    (cA : CPO A) (cB : CPO B) (cC : CPO C)
    (f : A → B) (g : B → C)
    (mf : MonoFun cA cB f) (mg : MonoFun cB cC g) :
    MonoFun cA cC (g ∘ f) where
  mono := fun _a _b hab => mg.mono _ _ (mf.mono _ _ hab)

/-- Identity is monotone -/
theorem mono_id {A : Type u} (cA : CPO A) : MonoFun cA cA id where
  mono := fun _ _ h => h

/-- The supremum of a directed family depends only on the family. -/
noncomputable def sup_congr {A : Type u} (cpo : CPO A) (d e : Directed A cpo.ord)
    (h : ∀ i, d.carrier i = e.carrier i) :
    Path (cpo.dirSup d).sup (cpo.dirSup e).sup :=
  cpo.ord.antisym _ _
    ((cpo.dirSup d).least _ fun i => h i ▸ (cpo.dirSup e).upper i)
    ((cpo.dirSup e).least _ fun i => (h i).symm ▸ (cpo.dirSup d).upper i)

/-- The composite of two Scott-continuous maps is Scott-continuous. -/
noncomputable def scott_comp {A : Type u} {B : Type v} {C : Type w}
    {cA : CPO A} {cB : CPO B} {cC : CPO C} {f : A → B} {g : B → C}
    (sf : ScottCont cA cB f) (sg : ScottCont cB cC g) :
    ScottCont cA cC (g ∘ f) where
  mono := mono_comp cA cB cC f g sf.mono sg.mono
  preserve_sup d :=
    Path.trans (Path.congrArg g (sf.preserve_sup d))
      (Path.trans (sg.preserve_sup (imageDirected cA cB f sf.mono d))
        (sup_congr cC _ _ fun _ => rfl))

-- ============================================================
-- SECTION 6: Compact Elements and Algebraic Domains
-- ============================================================

/-- A compact (finite) element, tested on directed families over the naturals. -/
structure Compact {A : Type u} (cpo : CPO A) (k : A) where
  compact : ∀ (d : Directed A cpo.ord),
    cpo.ord.le k (cpo.dirSup d).sup →
    Sigma fun (i : Nat) => PLift (cpo.ord.le k (d.carrier i))

/-- An algebraic domain: every element is a directed sup of compact elements below it -/
structure AlgebraicDomain (A : Type u) extends CPO A where
  basis : A → Directed A ord
  basis_compact : ∀ a i, Compact toCPO ((basis a).carrier i)
  basis_sup : ∀ a, Path (dirSup (basis a)).sup a

-- ============================================================
-- SECTION 7: Pointwise order on functions
-- ============================================================

/-- Pointwise order on functions -/
noncomputable def funLe {A : Type u} {B : Type v} (cB : CPO B) (f g : A → B) : Prop :=
  ∀ a, cB.ord.le (f a) (g a)

/-- Function space bottom -/
noncomputable def funBot {A : Type u} {B : Type v} (cB : CPO B) : A → B :=
  fun _ => cB.bottom.bot

/-- Function space bottom is least -/
theorem funBot_least {A : Type u} {B : Type v} (cB : CPO B) (g : A → B) :
    funLe cB (funBot cB) g :=
  fun a => cB.bottom.bot_le (g a)

/-- Pointwise order is reflexive -/
theorem funLe_refl {A : Type u} {B : Type v} (cB : CPO B) (f : A → B) :
    funLe cB f f :=
  fun a => cB.ord.refl_le (f a)

/-- Pointwise order is transitive -/
theorem funLe_trans {A : Type u} {B : Type v} (cB : CPO B) (f g h : A → B)
    (hfg : funLe cB f g) (hgh : funLe cB g h) : funLe cB f h :=
  fun a => cB.ord.trans_le _ _ _ (hfg a) (hgh a)

-- ============================================================
-- SECTION 8: Retracts and embedding-projection pairs
-- ============================================================

/-- A retraction pair -/
structure Retract (A : Type u) (B : Type v) where
  section_ : A → B
  retract_ : B → A
  retract_section : ∀ a, Path (retract_ (section_ a)) a

/-- An embedding-projection pair between two CPOs: both maps are
Scott-continuous, projecting after embedding is the identity, and embedding
after projecting lies below the identity. -/
structure EmbProj {A : Type u} {B : Type v} (cA : CPO A) (cB : CPO B) where
  embed : A → B
  proj : B → A
  embed_cont : ScottCont cA cB embed
  proj_cont : ScottCont cB cA proj
  ep_retract : ∀ a, Path (proj (embed a)) a
  embed_proj_le : ∀ b, cB.ord.le (embed (proj b)) b

/-- An embedding-projection pair gives a retract. -/
noncomputable def ep_to_retract {A : Type u} {B : Type v} {cA : CPO A} {cB : CPO B}
    (ep : EmbProj cA cB) : Retract A B where
  section_ := ep.embed
  retract_ := ep.proj
  retract_section := ep.ep_retract

/-- Projecting a composite embedding gives back the element. -/
noncomputable def ep_compose_retract {A : Type u} {B : Type v} {C : Type w}
    {cA : CPO A} {cB : CPO B} {cC : CPO C}
    (ep1 : EmbProj cA cB) (ep2 : EmbProj cB cC) (a : A) :
    Path (ep1.proj (ep2.proj (ep2.embed (ep1.embed a)))) a :=
  Path.trans (Path.congrArg ep1.proj (ep2.ep_retract (ep1.embed a))) (ep1.ep_retract a)

/-- The composite of two embedding-projection pairs. -/
noncomputable def ep_comp {A : Type u} {B : Type v} {C : Type w}
    {cA : CPO A} {cB : CPO B} {cC : CPO C}
    (ep1 : EmbProj cA cB) (ep2 : EmbProj cB cC) : EmbProj cA cC where
  embed := ep2.embed ∘ ep1.embed
  proj := ep1.proj ∘ ep2.proj
  embed_cont := scott_comp ep1.embed_cont ep2.embed_cont
  proj_cont := scott_comp ep2.proj_cont ep1.proj_cont
  ep_retract := ep_compose_retract ep1 ep2
  embed_proj_le c :=
    cC.ord.trans_le _ _ _
      (ep2.embed_cont.mono.mono _ _ (ep1.embed_proj_le (ep2.proj c)))
      (ep2.embed_proj_le c)

-- ============================================================
-- SECTION 9: Lower and upper sets
-- ============================================================

/-- A lower (downward closed) set. -/
structure HoareSet (A : Type u) (cpo : CPO A) where
  mem : A → Prop
  downward : ∀ a₁ b₁, cpo.ord.le a₁ b₁ → mem b₁ → mem a₁

/-- An upper (upward closed) set. -/
structure SmythSet (A : Type u) (cpo : CPO A) where
  mem : A → Prop
  upward : ∀ a₁ b₁, cpo.ord.le a₁ b₁ → mem a₁ → mem b₁

/-- The lower set of the elements below `a`. -/
noncomputable def hoareSingleton {A : Type u} (cpo : CPO A) (a : A) : HoareSet A cpo where
  mem := fun x => cpo.ord.le x a
  downward := fun _x _y hxy hya => cpo.ord.trans_le _ _ _ hxy hya

/-- The upper set of the elements above `a`. -/
noncomputable def smythSingleton {A : Type u} (cpo : CPO A) (a : A) : SmythSet A cpo where
  mem := fun x => cpo.ord.le a x
  upward := fun _x _y hxy hax => cpo.ord.trans_le _ _ _ hax hxy

-- ============================================================
-- SECTION 10: Example, the even numbers as a least fixed point
-- ============================================================

/-- Sets of naturals ordered by inclusion, with unions as suprema. -/
noncomputable def natSets : CPO (Nat → Prop) where
  ord :=
    { le := fun S T => ∀ n, S n → T n
      refl_le := fun _ _ h => h
      trans_le := fun _ _ _ hab hbc n h => hbc n (hab n h)
      antisym := fun _ _ hab hba =>
        Path.stepChain (funext fun n => propext ⟨hab n, hba n⟩) }
  bottom := { bot := fun _ => False, bot_le := fun _ _ h => h.elim }
  dirSup := fun d =>
    { sup := fun n => ∃ i, d.carrier i n
      upper := fun i _ h => ⟨i, h⟩
      least := fun _ hu n ⟨i, h⟩ => hu i n h }

/-- `S ↦ {0} ∪ (S + 2)`. -/
def addTwo (S : Nat → Prop) : Nat → Prop :=
  fun n => n = 0 ∨ ∃ m, S m ∧ n = m + 2

/-- `addTwo` is Scott-continuous. -/
noncomputable def addTwo_cont : ScottCont natSets natSets addTwo where
  mono := ⟨fun _ _ h _ hn =>
    hn.imp_right fun ⟨m, hm, e⟩ => ⟨m, h m hm, e⟩⟩
  preserve_sup d := Path.stepChain <| funext fun n => propext <| by
    constructor
    · rintro (h | ⟨m, ⟨i, hm⟩, e⟩)
      · exact ⟨0, Or.inl h⟩
      · exact ⟨i, Or.inr ⟨m, hm, e⟩⟩
    · rintro ⟨i, h | ⟨m, hm, e⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, ⟨i, hm⟩, e⟩

/-- The least fixed point of `addTwo`. -/
noncomputable def addTwoLfp : Nat → Prop :=
  (natSets.dirSup (kleeneDirected natSets addTwo addTwo_cont.mono)).sup

/-- The least fixed point of `addTwo` is the set of even numbers. -/
noncomputable def addTwoLfp_even : Path addTwoLfp (fun n => n % 2 = 0) := by
  have le_even : natSets.ord.le addTwoLfp (fun n => n % 2 = 0) := by
    refine lfp_least natSets addTwo addTwo_cont.mono _ ?_
    rintro n (rfl | ⟨m, hm, rfl⟩)
    · rfl
    · show (m + 2) % 2 = 0
      omega
  have mem : ∀ k, kleeneIter natSets addTwo (k + 1) (2 * k) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact Or.inr ⟨2 * k, ih, by omega⟩
  refine natSets.ord.antisym _ _ le_even fun n (hn : n % 2 = 0) => ?_
  have h2 : 2 * (n / 2) = n := by omega
  have h := mem (n / 2)
  rw [h2] at h
  exact ⟨n / 2 + 1, h⟩

end DomainTheoryDeep

end ComputationalPaths
