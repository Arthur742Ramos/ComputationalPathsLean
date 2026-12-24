/-
  Lattices via computational paths.

  A lattice, its modular, distributive, bounded and Boolean refinements,
  homomorphisms, congruences, ideals and filters, each with its laws given as
  paths. The results proved are: `latLeq` is a partial order in which `meet` is
  the greatest lower bound and which `join` describes equally well; Dedekind's
  transposition laws in a modular lattice; every distributive lattice is modular
  and satisfies the dual distributive law; complements in a bounded distributive
  lattice are unique, so double complement and De Morgan hold in a Boolean
  algebra. The examples at the end are checked by computation: the diamond is
  modular and not distributive, the pentagon is not modular, and `Bool` is a
  Boolean algebra.
-/
import ComputationalPaths.Path.Basic

/-!
# Lattices with their laws as paths

`PathLattice`, `ModularLattice`, `DistributiveLattice`, `BoundedLattice` and
`BooleanAlgebra` carry their laws as fields.

* `distributive_is_modular`, `dedekind_join_meet`, `dedekind_meet_join`,
  `complement_unique`, `BooleanAlgebra.complement_meet`: elementary lattice theory.
* `diamond_not_distributive`, `pentagon_not_modular`: the two five-element examples.
* `boolAlgebra`, `boolPrimeFilter`, `boolSeries`: examples on `Bool`.
-/

namespace ComputationalPaths

universe u v w

-- ============================================================================
-- Section 1: Lattice Structure via Computational Paths
-- ============================================================================

/-- A lattice structure with meet and join witnessed by computational paths -/
structure PathLattice (L : Type u) where
  meet : L → L → L
  join : L → L → L
  meet_idem : (a : L) → Path (meet a a) a
  join_idem : (a : L) → Path (join a a) a
  meet_comm : (a b : L) → Path (meet a b) (meet b a)
  join_comm : (a b : L) → Path (join a b) (join b a)
  meet_assoc : (a b c : L) → Path (meet (meet a b) c) (meet a (meet b c))
  join_assoc : (a b c : L) → Path (join (join a b) c) (join a (join b c))
  meet_join_absorb : (a b : L) → Path (meet a (join a b)) a
  join_meet_absorb : (a b : L) → Path (join a (meet a b)) a

variable {L : Type u}

-- ============================================================================
-- Section 2: The lattice order
-- ============================================================================

/-- Lattice order: `a ≤ b` iff `meet a b = a`, witnessed by a path. -/
noncomputable def latLeq (lat : PathLattice L) (a b : L) : Prop :=
  Nonempty (Path (lat.meet a b) a)

theorem latLeq_refl (lat : PathLattice L) (a : L) :
    latLeq lat a a :=
  ⟨lat.meet_idem a⟩

/-- The order described by `join`. -/
noncomputable def latLeqJoin (lat : PathLattice L) (a b : L) : Prop :=
  Nonempty (Path (lat.join a b) b)

/-- From `a ∧ b = a` to `a ∨ b = b`. -/
noncomputable def join_of_meet (lat : PathLattice L) {a b : L}
    (h : Path (lat.meet a b) a) : Path (lat.join a b) b :=
  Path.trans (Path.congrArg (lat.join · b) (Path.symm h))
    (Path.trans (lat.join_comm (lat.meet a b) b)
      (Path.trans (Path.congrArg (lat.join b ·) (lat.meet_comm a b))
        (lat.join_meet_absorb b a)))

/-- From `a ∨ b = b` to `a ∧ b = a`. -/
noncomputable def meet_of_join (lat : PathLattice L) {a b : L}
    (h : Path (lat.join a b) b) : Path (lat.meet a b) a :=
  Path.trans (Path.congrArg (lat.meet a ·) (Path.symm h)) (lat.meet_join_absorb a b)

/-- The two descriptions of the order agree. -/
theorem latLeq_iff_latLeqJoin (lat : PathLattice L) (a b : L) :
    latLeq lat a b ↔ latLeqJoin lat a b :=
  ⟨fun ⟨h⟩ => ⟨join_of_meet lat h⟩, fun ⟨h⟩ => ⟨meet_of_join lat h⟩⟩

theorem latLeq_antisymm (lat : PathLattice L) {a b : L}
    (hab : latLeq lat a b) (hba : latLeq lat b a) : a = b :=
  let ⟨p⟩ := hab
  let ⟨q⟩ := hba
  (Path.trans (Path.symm p) (Path.trans (lat.meet_comm a b) q)).toEq

theorem latLeq_trans (lat : PathLattice L) {a b c : L}
    (hab : latLeq lat a b) (hbc : latLeq lat b c) : latLeq lat a c :=
  let ⟨p⟩ := hab
  let ⟨q⟩ := hbc
  ⟨Path.trans (Path.congrArg (lat.meet · c) (Path.symm p))
    (Path.trans (lat.meet_assoc a b c)
      (Path.trans (Path.congrArg (lat.meet a ·) q) p))⟩

theorem meet_latLeq_left (lat : PathLattice L) (a b : L) :
    latLeq lat (lat.meet a b) a :=
  ⟨Path.trans (lat.meet_comm (lat.meet a b) a)
    (Path.trans (Path.symm (lat.meet_assoc a a b))
      (Path.congrArg (lat.meet · b) (lat.meet_idem a)))⟩

theorem meet_latLeq_right (lat : PathLattice L) (a b : L) :
    latLeq lat (lat.meet a b) b :=
  ⟨Path.trans (lat.meet_assoc a b b)
    (Path.congrArg (lat.meet a ·) (lat.meet_idem b))⟩

/-- Together with the two lemmas above: `meet a b` is the greatest lower bound. -/
theorem latLeq_meet (lat : PathLattice L) {a b c : L}
    (hca : latLeq lat c a) (hcb : latLeq lat c b) :
    latLeq lat c (lat.meet a b) :=
  let ⟨p⟩ := hca
  let ⟨q⟩ := hcb
  ⟨Path.trans (Path.symm (lat.meet_assoc c a b))
    (Path.trans (Path.congrArg (lat.meet · b) p) q)⟩

-- ============================================================================
-- Section 3: Modular Lattice
-- ============================================================================

/-- A modular lattice: satisfies the modular law -/
structure ModularLattice (L : Type u) extends PathLattice L where
  modular_law : (a b c : L) → Path (meet c a) c →
    Path (meet a (join b c)) (join (meet a b) c)

-- Modular law with commutativity
noncomputable def modular_comm_meet (ml : ModularLattice L) (a b c : L)
    (h : Path (ml.meet c a) c) :
    Path (ml.meet a (ml.join b c)) (ml.join c (ml.meet a b)) :=
  Path.trans (ml.modular_law a b c h) (ml.join_comm (ml.meet a b) c)

-- Self-modular identity
noncomputable def modular_self (ml : ModularLattice L) (a b : L) :
    Path (ml.meet a (ml.join b a)) (ml.join (ml.meet a b) a) :=
  ml.modular_law a b a (ml.meet_idem a)

-- Modular self-application yields absorption variant
noncomputable def modular_self_absorption (ml : ModularLattice L) (a b : L) :
    Path (ml.join (ml.meet a b) a) a :=
  Path.trans (ml.join_comm (ml.meet a b) a) (ml.join_meet_absorb a b)

/-- Dedekind transposition, upward: for `a ≤ x ≤ a ∨ b`, `a ∨ (b ∧ x) = x`. -/
noncomputable def dedekind_join_meet (ml : ModularLattice L) {a b x : L}
    (hax : Path (ml.meet a x) a) (hxab : Path (ml.meet x (ml.join a b)) x) :
    Path (ml.join a (ml.meet b x)) x :=
  Path.trans (ml.join_comm a (ml.meet b x))
    (Path.trans (Path.congrArg (ml.join · a) (ml.meet_comm b x))
      (Path.trans (Path.symm (ml.modular_law x b a hax))
        (Path.trans (Path.congrArg (ml.meet x ·) (ml.join_comm b a)) hxab)))

/-- Dedekind transposition, downward: for `a ∧ b ≤ y ≤ b`, `b ∧ (a ∨ y) = y`. -/
noncomputable def dedekind_meet_join (ml : ModularLattice L) {a b y : L}
    (haby : Path (ml.meet (ml.meet a b) y) (ml.meet a b)) (hyb : Path (ml.meet y b) y) :
    Path (ml.meet b (ml.join a y)) y :=
  Path.trans (ml.modular_law b a y hyb)
    (Path.trans (Path.congrArg (ml.join · y) (ml.meet_comm b a))
      (join_of_meet ml.toPathLattice haby))

-- ============================================================================
-- Section 4: Distributive Lattice
-- ============================================================================

/-- A distributive lattice: meet distributes over join -/
structure DistributiveLattice (L : Type u) extends PathLattice L where
  meet_join_distrib : (a b c : L) →
    Path (meet a (join b c)) (join (meet a b) (meet a c))

-- Distributivity with commutativity on result
noncomputable def distrib_comm (dl : DistributiveLattice L) (a b c : L) :
    Path (dl.meet a (dl.join b c)) (dl.join (dl.meet a c) (dl.meet a b)) :=
  Path.trans (dl.meet_join_distrib a b c)
    (dl.join_comm (dl.meet a b) (dl.meet a c))

-- Every distributive lattice is modular
noncomputable def distributive_is_modular (dl : DistributiveLattice L) :
    ModularLattice L :=
  { dl.toPathLattice with
    modular_law := fun a b c h =>
      Path.trans (dl.meet_join_distrib a b c)
        (Path.congrArg (dl.join (dl.meet a b) ·)
          (Path.trans (dl.meet_comm a c) h)) }

-- Distributivity with commutativity on input
noncomputable def distrib_comm_input (dl : DistributiveLattice L) (a b c : L) :
    Path (dl.meet a (dl.join c b)) (dl.join (dl.meet a c) (dl.meet a b)) :=
  Path.trans
    (Path.congrArg (dl.meet a ·) (dl.join_comm c b))
    (Path.trans (dl.meet_join_distrib a b c)
      (dl.join_comm (dl.meet a b) (dl.meet a c)))

/-- The dual distributive law follows from `meet_join_distrib`. -/
noncomputable def DistributiveLattice.join_meet_distrib (dl : DistributiveLattice L) (a b c : L) :
    Path (dl.join a (dl.meet b c)) (dl.meet (dl.join a b) (dl.join a c)) :=
  Path.symm <|
    Path.trans (dl.meet_join_distrib (dl.join a b) a c)
    (Path.trans (Path.congrArg (dl.join · (dl.meet (dl.join a b) c))
      (Path.trans (dl.meet_comm (dl.join a b) a) (dl.meet_join_absorb a b)))
    (Path.trans (Path.congrArg (dl.join a ·)
      (Path.trans (dl.meet_comm (dl.join a b) c)
        (Path.trans (dl.meet_join_distrib c a b)
          (Path.trans (Path.congrArg (dl.join · (dl.meet c b)) (dl.meet_comm c a))
            (Path.congrArg (dl.join (dl.meet a c) ·) (dl.meet_comm c b))))))
    (Path.trans (Path.symm (dl.join_assoc a (dl.meet a c) (dl.meet b c)))
      (Path.congrArg (dl.join · (dl.meet b c)) (dl.join_meet_absorb a c)))))

-- ============================================================================
-- Section 5: Bounded Lattices and Complements
-- ============================================================================

/-- A bounded lattice with top and bottom -/
structure BoundedLattice (L : Type u) extends PathLattice L where
  top : L
  bot : L
  meet_top : (a : L) → Path (meet a top) a
  join_bot : (a : L) → Path (join a bot) a
  meet_bot : (a : L) → Path (meet a bot) bot
  join_top : (a : L) → Path (join a top) top

/-- A complement of an element in a bounded lattice -/
structure Complement (bl : BoundedLattice L) (a : L) where
  comp : L
  meet_eq_bot : Path (bl.meet a comp) bl.bot
  join_eq_top : Path (bl.join a comp) bl.top

-- Top meet commutativity
noncomputable def top_meet_comm (bl : BoundedLattice L) (a : L) :
    Path (bl.meet bl.top a) a :=
  Path.trans (bl.meet_comm bl.top a) (bl.meet_top a)

-- Bot join commutativity
noncomputable def bot_join_comm (bl : BoundedLattice L) (a : L) :
    Path (bl.join bl.bot a) a :=
  Path.trans (bl.join_comm bl.bot a) (bl.join_bot a)

-- Complement meet is symmetric
noncomputable def complement_meet_symm (bl : BoundedLattice L) (a : L)
    (c : Complement bl a) :
    Path (bl.meet c.comp a) bl.bot :=
  Path.trans (bl.meet_comm c.comp a) c.meet_eq_bot

-- Complement join is symmetric
noncomputable def complement_join_symm (bl : BoundedLattice L) (a : L)
    (c : Complement bl a) :
    Path (bl.join c.comp a) bl.top :=
  Path.trans (bl.join_comm c.comp a) c.join_eq_top

/-- In a bounded lattice satisfying the distributive law, complements are unique. -/
noncomputable def complement_unique (bl : BoundedLattice L)
    (distrib : (a b c : L) →
      Path (bl.meet a (bl.join b c)) (bl.join (bl.meet a b) (bl.meet a c)))
    {a : L} (c d : Complement bl a) : Path c.comp d.comp :=
  have below : (x y : Complement bl a) → Path x.comp (bl.meet x.comp y.comp) := fun x y =>
    Path.trans (Path.symm (bl.meet_top x.comp))
      (Path.trans (Path.congrArg (bl.meet x.comp ·) (Path.symm y.join_eq_top))
        (Path.trans (distrib x.comp a y.comp)
          (Path.trans (Path.congrArg (bl.join · (bl.meet x.comp y.comp))
              (complement_meet_symm bl a x))
            (bot_join_comm bl (bl.meet x.comp y.comp)))))
  Path.trans (below c d)
    (Path.trans (bl.meet_comm c.comp d.comp) (Path.symm (below d c)))

-- ============================================================================
-- Section 6: Boolean Algebra
-- ============================================================================

/-- A Boolean algebra: complemented distributive lattice -/
structure BooleanAlgebra (L : Type u) extends BoundedLattice L where
  meet_join_distrib : (a b c : L) →
    Path (meet a (join b c)) (join (meet a b) (meet a c))
  complement : L → L
  compl_meet : (a : L) → Path (meet a (complement a)) bot
  compl_join : (a : L) → Path (join a (complement a)) top

namespace BooleanAlgebra

/-- A Boolean algebra is a distributive lattice. -/
noncomputable def toDistributive (ba : BooleanAlgebra L) : DistributiveLattice L :=
  { ba.toPathLattice with meet_join_distrib := ba.meet_join_distrib }

/-- The chosen complement, as a `Complement`. -/
noncomputable def complementOf (ba : BooleanAlgebra L) (a : L) :
    Complement ba.toBoundedLattice a :=
  ⟨ba.complement a, ba.compl_meet a, ba.compl_join a⟩

/-- Anything that behaves as a complement of `a` is `complement a`. -/
noncomputable def eq_complement (ba : BooleanAlgebra L) {a x : L}
    (hm : Path (ba.meet a x) ba.bot) (hj : Path (ba.join a x) ba.top) :
    Path x (ba.complement a) :=
  complement_unique ba.toBoundedLattice ba.meet_join_distrib
    ⟨x, hm, hj⟩ (ba.complementOf a)

noncomputable def complement_complement (ba : BooleanAlgebra L) (a : L) :
    Path (ba.complement (ba.complement a)) a :=
  Path.symm <| ba.eq_complement
    (complement_meet_symm ba.toBoundedLattice a (ba.complementOf a))
    (complement_join_symm ba.toBoundedLattice a (ba.complementOf a))

/-- De Morgan: the complement of a meet. -/
noncomputable def complement_meet (ba : BooleanAlgebra L) (a b : L) :
    Path (ba.complement (ba.meet a b)) (ba.join (ba.complement a) (ba.complement b)) := by
  refine Path.symm (ba.eq_complement ?_ ?_)
  · have left : Path (ba.meet (ba.meet a b) (ba.complement a)) ba.bot :=
      Path.trans (Path.congrArg (ba.meet · (ba.complement a)) (ba.meet_comm a b))
        (Path.trans (ba.meet_assoc b a (ba.complement a))
          (Path.trans (Path.congrArg (ba.meet b ·) (ba.compl_meet a)) (ba.meet_bot b)))
    have right : Path (ba.meet (ba.meet a b) (ba.complement b)) ba.bot :=
      Path.trans (ba.meet_assoc a b (ba.complement b))
        (Path.trans (Path.congrArg (ba.meet a ·) (ba.compl_meet b)) (ba.meet_bot a))
    exact Path.trans (ba.meet_join_distrib _ _ _)
      (Path.trans (Path.congrArg (ba.join · _) left)
        (Path.trans (Path.congrArg (ba.join ba.bot ·) right) (ba.join_bot ba.bot)))
  · have left : Path (ba.join (ba.join (ba.complement a) (ba.complement b)) a) ba.top :=
      Path.trans (ba.join_comm _ a)
        (Path.trans (Path.symm (ba.join_assoc a (ba.complement a) (ba.complement b)))
          (Path.trans (Path.congrArg (ba.join · (ba.complement b)) (ba.compl_join a))
            (Path.trans (ba.join_comm ba.top _) (ba.join_top _))))
    have right : Path (ba.join (ba.join (ba.complement a) (ba.complement b)) b) ba.top :=
      Path.trans (ba.join_assoc _ _ b)
        (Path.trans (Path.congrArg (ba.join (ba.complement a) ·)
            (Path.trans (ba.join_comm _ b) (ba.compl_join b)))
          (ba.join_top _))
    exact Path.trans (ba.join_comm _ _)
      (Path.trans (ba.toDistributive.join_meet_distrib _ a b)
        (Path.trans (Path.congrArg (ba.meet · _) left)
          (Path.trans (Path.congrArg (ba.meet ba.top ·) right) (ba.meet_idem ba.top))))

/-- De Morgan: the complement of a join. -/
noncomputable def complement_join (ba : BooleanAlgebra L) (a b : L) :
    Path (ba.complement (ba.join a b)) (ba.meet (ba.complement a) (ba.complement b)) :=
  have h : Path (ba.complement (ba.meet (ba.complement a) (ba.complement b)))
      (ba.join a b) :=
    Path.trans (ba.complement_meet _ _)
      (Path.trans (Path.congrArg (ba.join · _) (ba.complement_complement a))
        (Path.congrArg (ba.join a ·) (ba.complement_complement b)))
  Path.trans (Path.congrArg ba.complement (Path.symm h)) (ba.complement_complement _)

end BooleanAlgebra

-- ============================================================================
-- Section 7: Lattice Homomorphisms
-- ============================================================================

variable {M : Type v} {N : Type w}

/-- A lattice homomorphism preserving meet and join up to paths -/
structure LatticeHom (lat1 : PathLattice L) (lat2 : PathLattice M) where
  func : L → M
  preserves_meet : (a b : L) →
    Path (lat2.meet (func a) (func b)) (func (lat1.meet a b))
  preserves_join : (a b : L) →
    Path (lat2.join (func a) (func b)) (func (lat1.join a b))

-- Identity is a lattice homomorphism
noncomputable def id_lattice_hom (lat : PathLattice L) : LatticeHom lat lat where
  func := id
  preserves_meet := fun a b => Path.refl (lat.meet a b)
  preserves_join := fun a b => Path.refl (lat.join a b)

-- Composition of homomorphisms
noncomputable def hom_compose (lat1 : PathLattice L) (lat2 : PathLattice M) (lat3 : PathLattice N)
    (f : LatticeHom lat1 lat2) (g : LatticeHom lat2 lat3) :
    LatticeHom lat1 lat3 where
  func := g.func ∘ f.func
  preserves_meet := fun a b =>
    Path.trans (g.preserves_meet (f.func a) (f.func b))
      (Path.congrArg g.func (f.preserves_meet a b))
  preserves_join := fun a b =>
    Path.trans (g.preserves_join (f.func a) (f.func b))
      (Path.congrArg g.func (f.preserves_join a b))

-- Homomorphism preserves idempotency of meet
noncomputable def hom_preserves_meet_idem (lat1 : PathLattice L) (lat2 : PathLattice M)
    (h : LatticeHom lat1 lat2) (a : L) :
    Path (lat2.meet (h.func a) (h.func a)) (h.func a) :=
  Path.trans (h.preserves_meet a a) (Path.congrArg h.func (lat1.meet_idem a))

-- Homomorphism preserves idempotency of join
noncomputable def hom_preserves_join_idem (lat1 : PathLattice L) (lat2 : PathLattice M)
    (h : LatticeHom lat1 lat2) (a : L) :
    Path (lat2.join (h.func a) (h.func a)) (h.func a) :=
  Path.trans (h.preserves_join a a) (Path.congrArg h.func (lat1.join_idem a))

-- ============================================================================
-- Section 8: Lattice Congruences
-- ============================================================================

/-- A congruence relation on a lattice, witnessed by paths -/
structure LatticeCongruence (lat : PathLattice L) where
  rel : L → L → Prop
  rel_refl : (a : L) → rel a a
  rel_symm : (a b : L) → rel a b → rel b a
  rel_trans : (a b c : L) → rel a b → rel b c → rel a c
  compat_meet : (a b c d : L) → rel a b → rel c d →
    rel (lat.meet a c) (lat.meet b d)
  compat_join : (a b c d : L) → rel a b → rel c d →
    rel (lat.join a c) (lat.join b d)

-- Path congruence
noncomputable def path_congruence (lat : PathLattice L) : LatticeCongruence lat where
  rel := fun a b => Nonempty (Path a b)
  rel_refl := fun a => ⟨Path.refl a⟩
  rel_symm := fun _ _ ⟨p⟩ => ⟨Path.symm p⟩
  rel_trans := fun _ _ _ ⟨p⟩ ⟨q⟩ => ⟨Path.trans p q⟩
  compat_meet := fun _ _ _ _ ⟨p⟩ ⟨q⟩ =>
    ⟨Path.trans (Path.congrArg (lat.meet · _) p) (Path.congrArg (lat.meet _ ·) q)⟩
  compat_join := fun _ _ _ _ ⟨p⟩ ⟨q⟩ =>
    ⟨Path.trans (Path.congrArg (lat.join · _) p) (Path.congrArg (lat.join _ ·) q)⟩

-- ============================================================================
-- Section 9: Ideals and Filters
-- ============================================================================

/-- A lattice ideal: downward closed, closed under join -/
structure LatticeIdeal (lat : PathLattice L) where
  carrier : L → Prop
  nonempty : ∃ (a : L), carrier a
  join_closed : (a b : L) → carrier a → carrier b → carrier (lat.join a b)
  down_closed : (a b : L) → carrier b →
    Nonempty (Path (lat.meet a b) a) → carrier a

/-- A lattice filter: upward closed, closed under meet -/
structure LatticeFilter (lat : PathLattice L) where
  carrier : L → Prop
  nonempty : ∃ (a : L), carrier a
  meet_closed : (a b : L) → carrier a → carrier b → carrier (lat.meet a b)
  up_closed : (a b : L) → carrier a →
    Nonempty (Path (lat.join a b) b) → carrier b

-- ============================================================================
-- Section 10: Prime filters and irreducible elements
-- ============================================================================

/-- A prime filter in a distributive lattice. It is proper: some element is
outside it. -/
structure PrimeFilter (dl : DistributiveLattice L) extends LatticeFilter dl.toPathLattice where
  prime : (a b : L) → carrier (dl.join a b) → carrier a ∨ carrier b
  proper : ∃ a : L, ¬ carrier a

/-- A join-irreducible element: not the bottom, and not a join of two others. -/
structure JoinIrreducible (bl : BoundedLattice L) (j : L) : Prop where
  ne_bot : j ≠ bl.bot
  witness : (a b : L) → Nonempty (Path (bl.join a b) j) →
    Nonempty (Path a j) ∨ Nonempty (Path b j)

/-- A meet-irreducible element: not the top, and not a meet of two others. -/
structure MeetIrreducible (bl : BoundedLattice L) (m : L) : Prop where
  ne_top : m ≠ bl.top
  witness : (a b : L) → Nonempty (Path (bl.meet a b) m) →
    Nonempty (Path a m) ∨ Nonempty (Path b m)

-- ============================================================================
-- Section 11: Chains and composition series
-- ============================================================================

/-- A chain in a lattice -/
structure LatticeChain (lat : PathLattice L) (n : Nat) where
  elements : Fin (n + 1) → L
  ordered : (i : Fin n) →
    Nonempty (Path (lat.meet (elements ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                              (elements ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
                   (elements ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

/-- A composition series: a chain from bottom to top with no repeated neighbours
and no element strictly between two neighbours. -/
structure CompositionSeries (bl : BoundedLattice L) (n : Nat)
    extends LatticeChain bl.toPathLattice n where
  first_bot : Path (elements ⟨0, Nat.succ_pos n⟩) bl.bot
  last_top : Path (elements ⟨n, Nat.lt_succ_self n⟩) bl.top
  distinct : (i : Fin n) →
    elements ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠
      elements ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  maximal : (i : Fin n) → (x : L) →
    Nonempty (Path (bl.meet (elements ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x)
                   (elements ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) →
    Nonempty (Path (bl.meet x (elements ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) x) →
    Nonempty (Path x (elements ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) ∨
    Nonempty (Path x (elements ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

-- ============================================================================
-- Section 12: Examples on five elements and on Bool
-- ============================================================================

/-- Meet in the diamond: `0` below three incomparable atoms `1, 2, 3` below `4`. -/
def diamondMeet (a b : Fin 5) : Fin 5 :=
  if a = b then a else if a = 4 then b else if b = 4 then a else 0

/-- Join in the diamond. -/
def diamondJoin (a b : Fin 5) : Fin 5 :=
  if a = b then a else if a = 0 then b else if b = 0 then a else 4

/-- The diamond is a modular lattice. -/
noncomputable def diamond : ModularLattice (Fin 5) where
  meet := diamondMeet
  join := diamondJoin
  meet_idem a := Path.stepChain ((by decide : ∀ a, diamondMeet a a = a) a)
  join_idem a := Path.stepChain ((by decide : ∀ a, diamondJoin a a = a) a)
  meet_comm a b := Path.stepChain
    ((by decide : ∀ a b, diamondMeet a b = diamondMeet b a) a b)
  join_comm a b := Path.stepChain
    ((by decide : ∀ a b, diamondJoin a b = diamondJoin b a) a b)
  meet_assoc a b c := Path.stepChain
    ((by decide : ∀ a b c, diamondMeet (diamondMeet a b) c =
      diamondMeet a (diamondMeet b c)) a b c)
  join_assoc a b c := Path.stepChain
    ((by decide : ∀ a b c, diamondJoin (diamondJoin a b) c =
      diamondJoin a (diamondJoin b c)) a b c)
  meet_join_absorb a b := Path.stepChain
    ((by decide : ∀ a b, diamondMeet a (diamondJoin a b) = a) a b)
  join_meet_absorb a b := Path.stepChain
    ((by decide : ∀ a b, diamondJoin a (diamondMeet a b) = a) a b)
  modular_law a b c h := Path.stepChain
    ((by decide : ∀ a b c, diamondMeet c a = c →
      diamondMeet a (diamondJoin b c) = diamondJoin (diamondMeet a b) c) a b c h.toEq)

/-- No distributive lattice has the operations of the diamond. -/
theorem diamond_not_distributive :
    ¬ ∃ dl : DistributiveLattice (Fin 5), dl.toPathLattice = diamond.toPathLattice := by
  rintro ⟨dl, h⟩
  have hm : dl.meet = diamondMeet := _root_.congrArg PathLattice.meet h
  have hj : dl.join = diamondJoin := _root_.congrArg PathLattice.join h
  have key := (dl.meet_join_distrib 1 2 3).toEq
  rw [hm, hj] at key
  exact absurd key (by decide)

/-- The order of the pentagon: `0 < 1 < 2 < 4` and `0 < 3 < 4`. -/
def pentagonLe (a b : Fin 5) : Bool :=
  a = b || a = 0 || b = 4 || (a = 1 && b = 2)

/-- Meet in the pentagon. -/
def pentagonMeet (a b : Fin 5) : Fin 5 :=
  if pentagonLe a b then a else if pentagonLe b a then b else 0

/-- Join in the pentagon. -/
def pentagonJoin (a b : Fin 5) : Fin 5 :=
  if pentagonLe a b then b else if pentagonLe b a then a else 4

/-- The pentagon is a lattice. -/
noncomputable def pentagon : PathLattice (Fin 5) where
  meet := pentagonMeet
  join := pentagonJoin
  meet_idem a := Path.stepChain ((by decide : ∀ a, pentagonMeet a a = a) a)
  join_idem a := Path.stepChain ((by decide : ∀ a, pentagonJoin a a = a) a)
  meet_comm a b := Path.stepChain
    ((by decide : ∀ a b, pentagonMeet a b = pentagonMeet b a) a b)
  join_comm a b := Path.stepChain
    ((by decide : ∀ a b, pentagonJoin a b = pentagonJoin b a) a b)
  meet_assoc a b c := Path.stepChain
    ((by decide : ∀ a b c, pentagonMeet (pentagonMeet a b) c =
      pentagonMeet a (pentagonMeet b c)) a b c)
  join_assoc a b c := Path.stepChain
    ((by decide : ∀ a b c, pentagonJoin (pentagonJoin a b) c =
      pentagonJoin a (pentagonJoin b c)) a b c)
  meet_join_absorb a b := Path.stepChain
    ((by decide : ∀ a b, pentagonMeet a (pentagonJoin a b) = a) a b)
  join_meet_absorb a b := Path.stepChain
    ((by decide : ∀ a b, pentagonJoin a (pentagonMeet a b) = a) a b)

/-- The pentagon is not modular. -/
theorem pentagon_not_modular :
    ¬ ∃ ml : ModularLattice (Fin 5), ml.toPathLattice = pentagon := by
  rintro ⟨ml, h⟩
  have hm : ml.meet = pentagonMeet := _root_.congrArg PathLattice.meet h
  have hj : ml.join = pentagonJoin := _root_.congrArg PathLattice.join h
  have h12 : ml.meet 1 2 = 1 := by rw [hm]; decide
  have key := (ml.modular_law 2 3 1 (Path.stepChain h12)).toEq
  rw [hm, hj] at key
  exact absurd key (by decide)

/-- `Bool` with `&&`, `||` and `!` is a Boolean algebra. -/
noncomputable def boolAlgebra : BooleanAlgebra Bool where
  meet := and
  join := or
  meet_idem a := Path.stepChain (Bool.and_self a)
  join_idem a := Path.stepChain (Bool.or_self a)
  meet_comm a b := Path.stepChain (Bool.and_comm a b)
  join_comm a b := Path.stepChain (Bool.or_comm a b)
  meet_assoc a b c := Path.stepChain (Bool.and_assoc a b c)
  join_assoc a b c := Path.stepChain (Bool.or_assoc a b c)
  meet_join_absorb a b := Path.stepChain
    ((by decide : ∀ a b : Bool, (a && (a || b)) = a) a b)
  join_meet_absorb a b := Path.stepChain
    ((by decide : ∀ a b : Bool, (a || (a && b)) = a) a b)
  top := true
  bot := false
  meet_top a := Path.stepChain (Bool.and_true a)
  join_bot a := Path.stepChain (Bool.or_false a)
  meet_bot a := Path.stepChain (Bool.and_false a)
  join_top a := Path.stepChain (Bool.or_true a)
  meet_join_distrib a b c := Path.stepChain
    ((by decide : ∀ a b c : Bool, (a && (b || c)) = (a && b || a && c)) a b c)
  complement := not
  compl_meet a := Path.stepChain (Bool.and_not_self a)
  compl_join a := Path.stepChain (Bool.or_not_self a)

/-- In `Bool` the elements above `true` form a prime filter. -/
noncomputable def boolPrimeFilter : PrimeFilter boolAlgebra.toDistributive where
  carrier a := a = true
  nonempty := ⟨true, rfl⟩
  meet_closed a b ha hb := by
    show (a && b) = true
    rw [ha, hb]; rfl
  up_closed a b ha hab := by
    obtain ⟨p⟩ := hab
    have h : (a || b) = b := p.toEq
    rw [ha] at h
    exact h.symm
  prime a b h := by
    have h' : (a || b) = true := h
    exact (Bool.or_eq_true a b).mp h'
  proper := ⟨false, Bool.false_ne_true⟩

/-- `false < true` is a composition series of `Bool`. -/
noncomputable def boolSeries : CompositionSeries boolAlgebra.toBoundedLattice 1 where
  elements i := decide (i = 1)
  ordered i := by
    refine ⟨Path.stepChain ?_⟩
    revert i
    show ∀ i : Fin 1, _
    decide
  first_bot := Path.stepChain rfl
  last_top := Path.stepChain rfl
  distinct i := by
    revert i
    decide
  maximal i x _ _ := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    cases x
    · exact Or.inl ⟨Path.stepChain rfl⟩
    · exact Or.inr ⟨Path.stepChain rfl⟩

end ComputationalPaths
