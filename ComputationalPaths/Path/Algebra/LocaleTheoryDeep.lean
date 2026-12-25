/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Frames and Nuclei

Frames with their lattice laws and suprema witnessed by computational paths,
frame homomorphisms, nuclei, points and spatial locales, the well-inside
relation, and regular and Boolean frames.  The predicates on a type are the
example throughout.  Products of locales, compactness and localic groups are
not treated, and neither is the frame of fixed points of a nucleus.

Main results:
* `meet_join_distrib`: in a frame, meet distributes over binary join
* `frameHom_pres_bot`, `frameHom_pres_join`: frame homomorphisms preserve them
* `closedNucleus`: `x ↦ a ∨ x` is a nucleus, while `not_nucleus_meet` says
  that `x ↦ a ∧ x` is none unless `a` is the top
* `predSpatial`: the frame of predicates on a type is spatial
* `boolean_regular`: a Boolean frame is regular
-/

namespace LocaleTheoryDeep

universe u

open ComputationalPaths
open ComputationalPaths.Path

-- ============================================================
-- §1  FRAME STRUCTURE
-- ============================================================

/-- A frame: a bounded lattice with all suprema indexed by types in `Type u`, in
which binary meet distributes over them. -/
structure Frame (F : Type u) where
  top   : F
  bot   : F
  meet  : F → F → F
  join  : F → F → F
  sup   : {I : Type u} → (I → F) → F
  -- Lattice laws
  meet_comm    : (a b : F) → Path (meet a b) (meet b a)
  meet_assoc   : (a b c : F) → Path (meet (meet a b) c) (meet a (meet b c))
  meet_idem    : (a : F) → Path (meet a a) a
  join_comm    : (a b : F) → Path (join a b) (join b a)
  join_assoc   : (a b c : F) → Path (join (join a b) c) (join a (join b c))
  join_idem    : (a : F) → Path (join a a) a
  absorb_mj    : (a b : F) → Path (meet a (join a b)) a
  absorb_jm    : (a b : F) → Path (join a (meet a b)) a
  meet_top     : (a : F) → Path (meet a top) a
  join_bot     : (a : F) → Path (join a bot) a
  meet_bot     : (a : F) → Path (meet a bot) bot
  join_top     : (a : F) → Path (join a top) top
  -- `sup b` is the least upper bound of `b`
  sup_upper    : {I : Type u} → (b : I → F) → (i : I) →
                   Path (meet (b i) (sup b)) (b i)
  sup_least    : {I : Type u} → (b : I → F) → (c : F) →
                   ((i : I) → Path (meet (b i) c) (b i)) →
                   Path (meet (sup b) c) (sup b)
  -- Infinite distributivity: a ∧ (⋁ᵢ bᵢ) = ⋁ᵢ (a ∧ bᵢ)
  inf_dist     : (a : F) → {I : Type u} → (b : I → F) →
                   Path (meet a (sup b)) (sup (fun i => meet a (b i)))

variable {F : Type u} (fr : Frame F)

/-! ### The order

`a` is below `b` when `meet a b = a`. -/

private theorem le_antisymm {a b : F} (h₁ : fr.meet a b = a) (h₂ : fr.meet b a = b) :
    a = b :=
  h₁.symm.trans ((fr.meet_comm a b).toEq.trans h₂)

private theorem bot_le (a : F) : fr.meet fr.bot a = fr.bot :=
  (fr.meet_comm fr.bot a).toEq.trans (fr.meet_bot a).toEq

private theorem join_le {a b c : F} (h₁ : fr.meet a c = a) (h₂ : fr.meet b c = b) :
    fr.meet (fr.join a b) c = fr.join a b := by
  have key : ∀ x, fr.meet x c = x → fr.join x c = c := by
    intro x hx
    calc fr.join x c = fr.join c (fr.meet c x) := by
          rw [(fr.join_comm x c).toEq, (fr.meet_comm c x).toEq, hx]
      _ = c := (fr.absorb_jm c x).toEq
  have h : fr.join (fr.join a b) c = c := by
    rw [(fr.join_assoc a b c).toEq, key b h₂, key a h₁]
  have := (fr.absorb_mj (fr.join a b) c).toEq
  rwa [h] at this

/-- The two-element family with values `a` and `b`. -/
def pair (a b : F) : ULift.{u} Bool → F := fun i => cond i.down a b

/-- Binary join is the supremum of the two-element family. -/
noncomputable def join_eq_sup (a b : F) : Path (fr.join a b) (fr.sup (pair a b)) :=
  Path.stepChain (le_antisymm fr
    (join_le fr (fr.sup_upper (pair a b) ⟨true⟩).toEq
      (fr.sup_upper (pair a b) ⟨false⟩).toEq)
    (fr.sup_least (pair a b) (fr.join a b) (fun i => by
      obtain ⟨i⟩ := i
      cases i
      · exact Path.stepChain (show fr.meet b (fr.join a b) = b by
          rw [(fr.join_comm a b).toEq]; exact (fr.absorb_mj b a).toEq)
      · exact fr.absorb_mj a b)).toEq)

/-- Meet distributes over binary join. -/
noncomputable def meet_join_distrib (a b c : F) :
    Path (fr.meet a (fr.join b c)) (fr.join (fr.meet a b) (fr.meet a c)) :=
  Path.stepChain (by
    have h : (fun i => fr.meet a (pair b c i)) = pair (fr.meet a b) (fr.meet a c) := by
      funext i
      obtain ⟨i⟩ := i
      cases i <;> rfl
    rw [(join_eq_sup fr b c).toEq, (fr.inf_dist a (pair b c)).toEq, h,
      ← (join_eq_sup fr (fr.meet a b) (fr.meet a c)).toEq])

/-- The supremum of the empty family is the bottom. -/
noncomputable def sup_empty (b : PEmpty.{u + 1} → F) : Path (fr.sup b) fr.bot :=
  Path.stepChain (le_antisymm fr
    (fr.sup_least b fr.bot (fun i => nomatch i)).toEq (bot_le fr _))

/-- The supremum of a one-element family is that element. -/
noncomputable def sup_punit (a : F) : Path (fr.sup (fun _ : PUnit.{u + 1} => a)) a :=
  Path.stepChain (le_antisymm fr
    (fr.sup_least (fun _ : PUnit.{u + 1} => a) a (fun _ => fr.meet_idem a)).toEq
    (fr.sup_upper (fun _ : PUnit.{u + 1} => a) PUnit.unit).toEq)

-- ============================================================
-- §2  FRAME HOMOMORPHISMS
-- ============================================================

/-- A frame homomorphism preserves finite meets and arbitrary suprema. -/
structure FrameHom (F G : Type u) (frF : Frame F) (frG : Frame G) where
  fn           : F → G
  pres_top     : Path (fn frF.top) frG.top
  pres_meet    : (a b : F) → Path (fn (frF.meet a b)) (frG.meet (fn a) (fn b))
  pres_sup     : {I : Type u} → (s : I → F) →
                   Path (fn (frF.sup s)) (frG.sup (fun i => fn (s i)))

variable {G : Type u} {frG : Frame G}

/-- Composition of frame homomorphisms. -/
noncomputable def frameHom_comp {H : Type u} {frH : Frame H}
    (g : FrameHom G H frG frH) (f : FrameHom F G fr frG) :
    FrameHom F H fr frH where
  fn := fun x => g.fn (f.fn x)
  pres_top :=
    Path.trans (Path.congrArg g.fn f.pres_top) g.pres_top
  pres_meet := fun a b =>
    Path.trans (Path.congrArg g.fn (f.pres_meet a b)) (g.pres_meet (f.fn a) (f.fn b))
  pres_sup := fun s =>
    Path.trans (Path.congrArg g.fn (f.pres_sup s)) (g.pres_sup (fun i => f.fn (s i)))

/-- The identity frame homomorphism. -/
noncomputable def frameHom_id : FrameHom F F fr fr where
  fn := id
  pres_top := Path.refl _
  pres_meet := fun _ _ => Path.refl _
  pres_sup := fun _ => Path.refl _

/-- A frame homomorphism preserves the bottom. -/
noncomputable def frameHom_pres_bot (h : FrameHom F G fr frG) :
    Path (h.fn fr.bot) frG.bot :=
  let e : PEmpty.{u + 1} → F := fun i => nomatch i
  Path.trans (Path.congrArg h.fn (Path.symm (sup_empty fr e)))
    (Path.trans (h.pres_sup e) (sup_empty frG (fun i => h.fn (e i))))

/-- A frame homomorphism preserves binary joins. -/
noncomputable def frameHom_pres_join (h : FrameHom F G fr frG) (a b : F) :
    Path (h.fn (fr.join a b)) (frG.join (h.fn a) (h.fn b)) :=
  have e : (fun i => h.fn (pair a b i)) = pair (h.fn a) (h.fn b) := by
    funext i
    obtain ⟨i⟩ := i
    cases i <;> rfl
  Path.trans (Path.congrArg h.fn (join_eq_sup fr a b))
    (Path.trans (h.pres_sup (pair a b))
      (Path.trans (Path.stepChain (_root_.congrArg frG.sup e))
        (Path.symm (join_eq_sup frG (h.fn a) (h.fn b)))))

-- ============================================================
-- §3  NUCLEI
-- ============================================================

/-- A nucleus on a frame: an inflationary, idempotent, meet-preserving map. -/
structure Nucleus (F : Type u) (fr : Frame F) where
  j          : F → F
  inflate    : (a : F) → Path (fr.meet a (j a)) a
  idempotent : (a : F) → Path (j (j a)) (j a)
  pres_meet  : (a b : F) → Path (j (fr.meet a b)) (fr.meet (j a) (j b))

variable {fr}
variable (nu : Nucleus F fr)

/-- A nucleus preserves the top. -/
noncomputable def nucleus_pres_top : Path (nu.j fr.top) fr.top :=
  Path.trans (Path.symm (fr.meet_top (nu.j fr.top)))
    (Path.trans (Path.symm (fr.meet_comm fr.top (nu.j fr.top))) (nu.inflate fr.top))

/-- A nucleus is monotone. -/
noncomputable def nucleus_monotone_witness (a b : F) (p : Path (fr.meet a b) a) :
    Path (fr.meet (nu.j a) (nu.j b)) (nu.j a) :=
  Path.trans (Path.symm (nu.pres_meet a b)) (Path.congrArg nu.j p)

/-- Applying a nucleus twice to a meet gives the meet of the images. -/
noncomputable def nucleus_meet_idem (a b : F) :
    Path (nu.j (nu.j (fr.meet a b))) (fr.meet (nu.j a) (nu.j b)) :=
  Path.trans (nu.idempotent (fr.meet a b)) (nu.pres_meet a b)

/-- The meet of two fixed points of a nucleus is a fixed point. -/
noncomputable def sublocale_meet_closed (a b : F)
    (pa : Path (nu.j a) a) (pb : Path (nu.j b) b) :
    Path (nu.j (fr.meet a b)) (fr.meet a b) :=
  Path.trans (nu.pres_meet a b)
    (Path.trans (Path.congrArg (fun x => fr.meet x (nu.j b)) pa)
      (Path.congrArg (fun x => fr.meet a x) pb))

variable (fr)

/-- The closed nucleus of `a`: `x ↦ a ∨ x`. -/
noncomputable def closedNucleus (a : F) : Nucleus F fr where
  j := fun x => fr.join a x
  inflate := fun x => Path.stepChain (by
    rw [(fr.join_comm a x).toEq]
    exact (fr.absorb_mj x a).toEq)
  idempotent := fun x => Path.stepChain (by
    rw [← (fr.join_assoc a a x).toEq, (fr.join_idem a).toEq])
  pres_meet := fun x y => Path.stepChain (by
    symm
    calc fr.meet (fr.join a x) (fr.join a y)
        = fr.join (fr.meet (fr.join a x) a) (fr.meet (fr.join a x) y) :=
          (meet_join_distrib fr _ _ _).toEq
      _ = fr.join a (fr.meet y (fr.join a x)) := by
          rw [(fr.meet_comm (fr.join a x) a).toEq, (fr.absorb_mj a x).toEq,
            (fr.meet_comm (fr.join a x) y).toEq]
      _ = fr.join a (fr.join (fr.meet y a) (fr.meet y x)) := by
          rw [(meet_join_distrib fr y a x).toEq]
      _ = fr.join a (fr.meet x y) := by
          rw [← (fr.join_assoc a _ _).toEq, (fr.meet_comm y a).toEq,
            (fr.absorb_jm a y).toEq, (fr.meet_comm y x).toEq])

/-- Unless `a` is the top, `x ↦ a ∧ x` is not a nucleus: it isn't inflationary. -/
theorem not_nucleus_meet (a : F) (ha : a ≠ fr.top) :
    ¬ ∃ nu : Nucleus F fr, ∀ x, nu.j x = fr.meet a x := by
  rintro ⟨nu, h⟩
  have h1 := (nu.inflate fr.top).toEq
  rw [h, (fr.meet_top a).toEq, (fr.meet_comm fr.top a).toEq, (fr.meet_top a).toEq] at h1
  exact ha h1

-- ============================================================
-- §4  POINTS AND SPATIAL LOCALES
-- ============================================================

/-- A point of a locale: a frame homomorphism to the two-element frame. -/
structure LocalePoint (F : Type u) (fr : Frame F) where
  pt : F → Bool
  pres_top  : Path (pt fr.top) true
  pres_meet : (a b : F) → Path (pt (fr.meet a b)) (pt a && pt b)
  pres_sup  : ∀ {I : Type u} (b : I → F), pt (fr.sup b) = true ↔ ∃ i, pt (b i) = true

/-- A spatial locale has enough points to separate the elements. -/
structure SpatialLocale (F : Type u) (fr : Frame F) where
  points : Type u
  eval   : points → LocalePoint F fr
  sep    : (a b : F) →
           ((p : points) → Path ((eval p).pt a) ((eval p).pt b)) →
           Path a b

-- ============================================================
-- §5  REGULAR AND BOOLEAN FRAMES
-- ============================================================

/-- The "well-inside" relation. -/
structure WellInside (F : Type u) (fr : Frame F) (a b : F) where
  complement : F
  disj       : Path (fr.meet a complement) fr.bot
  cover      : Path (fr.join b complement) fr.top

/-- A regular locale: every element is a join of elements well-inside it. -/
structure RegularLocale (F : Type u) (fr : Frame F) where
  reg_family : (a : F) → Type u
  reg_elems  : (a : F) → reg_family a → F
  reg_well   : (a : F) → (i : reg_family a) → WellInside F fr (reg_elems a i) a
  reg_join   : (a : F) → Path (fr.sup (reg_elems a)) a

/-- A Boolean frame: every element has a complement. -/
structure BooleanFrame (F : Type u) (fr : Frame F) where
  compl       : F → F
  compl_meet  : (a : F) → Path (fr.meet a (compl a)) fr.bot
  compl_join  : (a : F) → Path (fr.join a (compl a)) fr.top

/-- In a Boolean frame every element is well-inside itself. -/
noncomputable def boolean_wellInside (bf : BooleanFrame F fr) (a : F) :
    WellInside F fr a a where
  complement := bf.compl a
  disj := bf.compl_meet a
  cover := bf.compl_join a

/-- A Boolean frame is regular. -/
noncomputable def boolean_regular (bf : BooleanFrame F fr) : RegularLocale F fr where
  reg_family := fun _ => PUnit.{u + 1}
  reg_elems := fun a _ => a
  reg_well := fun a _ => boolean_wellInside fr bf a
  reg_join := fun a => sup_punit fr a

-- ============================================================
-- §6  EXAMPLE: PREDICATES ON A TYPE
-- ============================================================

/-- The frame of predicates on a type, with `∃` as supremum. -/
noncomputable def predFrame (α : Type u) : Frame (α → Prop) where
  top := fun _ => True
  bot := fun _ => False
  meet := fun p q x => p x ∧ q x
  join := fun p q x => p x ∨ q x
  sup := fun b x => ∃ i, b i x
  meet_comm := fun _ _ => Path.stepChain (funext fun _ => propext And.comm)
  meet_assoc := fun _ _ _ => Path.stepChain (funext fun _ => propext and_assoc)
  meet_idem := fun p => Path.stepChain (funext fun x => propext (and_self_iff (a := p x)))
  join_comm := fun _ _ => Path.stepChain (funext fun _ => propext Or.comm)
  join_assoc := fun _ _ _ => Path.stepChain (funext fun _ => propext or_assoc)
  join_idem := fun p => Path.stepChain (funext fun x => propext (or_self_iff (a := p x)))
  absorb_mj := fun _ _ => Path.stepChain
    (funext fun _ => propext ⟨And.left, fun h => ⟨h, Or.inl h⟩⟩)
  absorb_jm := fun _ _ => Path.stepChain
    (funext fun _ => propext ⟨fun h => h.elim id And.left, Or.inl⟩)
  meet_top := fun p => Path.stepChain (funext fun x => and_true (p x))
  join_bot := fun p => Path.stepChain (funext fun x => or_false (p x))
  meet_bot := fun p => Path.stepChain (funext fun x => and_false (p x))
  join_top := fun p => Path.stepChain (funext fun x => or_true (p x))
  sup_upper := fun _ i => Path.stepChain
    (funext fun _ => propext ⟨And.left, fun h => ⟨h, i, h⟩⟩)
  sup_least := fun _ _ h => Path.stepChain (funext fun x => propext
    ⟨And.left, fun ⟨i, hi⟩ => ⟨⟨i, hi⟩, (Eq.mpr (congrFun (h i).toEq x) hi).2⟩⟩)
  inf_dist := fun _ _ _ => Path.stepChain (funext fun _ => propext
    ⟨fun ⟨ha, i, hi⟩ => ⟨i, ha, hi⟩, fun ⟨i, ha, hi⟩ => ⟨ha, i, hi⟩⟩)

open Classical in
/-- An element of the type is a point of the frame of its predicates. -/
noncomputable def predPoint {α : Type u} (x : α) : LocalePoint (α → Prop) (predFrame α) where
  pt := fun p => decide (p x)
  pres_top := Path.stepChain (by simp [predFrame])
  pres_meet := fun _ _ => Path.stepChain (by simp [predFrame])
  pres_sup := fun b => by
    simp only [decide_eq_true_eq]
    exact Iff.rfl

/-- The frame of predicates on a type is spatial. -/
noncomputable def predSpatial (α : Type u) : SpatialLocale (α → Prop) (predFrame α) where
  points := α
  eval := predPoint
  sep := fun _ _ h => Path.stepChain (funext fun x =>
    propext (by
      classical
      exact decide_eq_decide.mp (h x).toEq))

/-- The frame of predicates is Boolean, with negation as complement. -/
noncomputable def predBoolean (α : Type u) : BooleanFrame (α → Prop) (predFrame α) where
  compl := fun p x => ¬ p x
  compl_meet := fun _ => Path.stepChain (funext fun _ => propext
    ⟨fun h => h.2 h.1, False.elim⟩)
  compl_join := fun p => Path.stepChain (funext fun x => propext
    ⟨fun _ => trivial, fun _ => Classical.em (p x)⟩)

end LocaleTheoryDeep
