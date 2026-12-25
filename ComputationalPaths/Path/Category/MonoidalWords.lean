/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# Words in a free monoidal category

Tensor words over a type of atoms (`MonExpr`), the associator and unitor moves
between them (`MonStep`), and the relation of being linked by a chain of such
moves and their inverses (`MonPath`). Every word is linked to the right-nested
word on the same atoms, so two words are linked exactly when their lists of
atoms are equal (`nonempty_path_iff`), and this can be decided. Adding the
braiding (`BraidPath`), two words are linked exactly when the atoms of one are a
permutation of the atoms of the other (`braidPath_iff`).

`MonPath` and `BraidPath` are propositions: they say that a link exists and do
not distinguish links. That the links of a free monoidal category are unique,
Mac Lane's coherence theorem, is `BicategoryData.Canonical.eval_unique` in
`ComputationalPaths/Path/Category/TwoCategories.lean`, the one-object case.

## References

- Mac Lane, "Categories for the Working Mathematician", Ch. VII
-/

namespace ComputationalPaths
namespace MonoidalCoherence

universe u

/-! ## Monoidal expressions -/

/-- Parenthesized tensor expressions over atoms from `α`. -/
inductive MonExpr (α : Type u) where
  | unit : MonExpr α
  | atom : α → MonExpr α
  | tensor : MonExpr α → MonExpr α → MonExpr α
  deriving Repr, BEq, DecidableEq

namespace MonExpr

variable {α : Type u}

/-- The atoms in left-to-right order: the value of a word in the free monoid. -/
def atoms : MonExpr α → List α
  | unit => []
  | atom a => [a]
  | tensor l r => l.atoms ++ r.atoms

/-- The right-nested word on a list of atoms. -/
def ofList : List α → MonExpr α
  | [] => unit
  | [a] => atom a
  | a :: rest => tensor (atom a) (ofList rest)

/-- The atoms of `ofList xs` are `xs`. -/
theorem atoms_ofList : ∀ (xs : List α), (ofList xs).atoms = xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp [ofList, atoms]
    exact atoms_ofList (b :: rest)

/-- The right-nested word on the atoms of `e`. -/
def normalize (e : MonExpr α) : MonExpr α :=
  ofList e.atoms

/-- Normalization is idempotent. -/
theorem normalize_idempotent (e : MonExpr α) :
    (normalize e).normalize = normalize e := by
  unfold normalize
  rw [atoms_ofList]

/-- Normalization preserves the value in the free monoid. -/
theorem eval_normalize (e : MonExpr α) : (normalize e).atoms = e.atoms :=
  atoms_ofList e.atoms

/-- Two expressions with the same atoms have the same normal form. -/
theorem normalize_eq_of_atoms_eq {e₁ e₂ : MonExpr α}
    (h : e₁.atoms = e₂.atoms) : e₁.normalize = e₂.normalize := by
  simp [normalize, h]

theorem atoms_tensor (l r : MonExpr α) :
    (tensor l r).atoms = l.atoms ++ r.atoms := rfl

theorem ofList_nil : ofList ([] : List α) = unit := rfl
theorem ofList_singleton (a : α) : ofList [a] = atom a := rfl

end MonExpr

/-! ## Elementary structural moves -/

/-- One associator or unitor move, possibly inside a tensor product. -/
inductive MonStep (α : Type u) : MonExpr α → MonExpr α → Type (u + 1) where
  | assoc_fwd (a b c : MonExpr α) :
      MonStep α (MonExpr.tensor a (MonExpr.tensor b c))
               (MonExpr.tensor (MonExpr.tensor a b) c)
  | assoc_bwd (a b c : MonExpr α) :
      MonStep α (MonExpr.tensor (MonExpr.tensor a b) c)
               (MonExpr.tensor a (MonExpr.tensor b c))
  | left_unitor (a : MonExpr α) :
      MonStep α (MonExpr.tensor MonExpr.unit a) a
  | left_unitor_inv (a : MonExpr α) :
      MonStep α a (MonExpr.tensor MonExpr.unit a)
  | right_unitor (a : MonExpr α) :
      MonStep α (MonExpr.tensor a MonExpr.unit) a
  | right_unitor_inv (a : MonExpr α) :
      MonStep α a (MonExpr.tensor a MonExpr.unit)
  | tensor_cong_left {a a' : MonExpr α} (b : MonExpr α) :
      MonStep α a a' →
      MonStep α (MonExpr.tensor a b) (MonExpr.tensor a' b)
  | tensor_cong_right (a : MonExpr α) {b b' : MonExpr α} :
      MonStep α b b' →
      MonStep α (MonExpr.tensor a b) (MonExpr.tensor a b')

namespace MonStep

variable {α : Type u}

/-- Every step preserves atoms. -/
theorem atoms_preserved {e₁ e₂ : MonExpr α} (s : MonStep α e₁ e₂) :
    e₁.atoms = e₂.atoms := by
  induction s with
  | assoc_fwd a b c => simp [MonExpr.atoms, List.append_assoc]
  | assoc_bwd a b c => simp [MonExpr.atoms, List.append_assoc]
  | left_unitor a => simp [MonExpr.atoms]
  | left_unitor_inv a => simp [MonExpr.atoms]
  | right_unitor a => simp [MonExpr.atoms]
  | right_unitor_inv a => simp [MonExpr.atoms]
  | tensor_cong_left b _ ih => simp [MonExpr.atoms, ih]
  | tensor_cong_right a _ ih => simp [MonExpr.atoms, ih]

end MonStep

/-! ## Links: chains of moves and their inverses -/

/-- Two words are linked by a chain of structural moves and their inverses. -/
inductive MonPath (α : Type u) : MonExpr α → MonExpr α → Prop where
  | refl (e : MonExpr α) : MonPath α e e
  | step {e₁ e₂ : MonExpr α} : MonStep α e₁ e₂ → MonPath α e₁ e₂
  | trans {e₁ e₂ e₃ : MonExpr α} :
      MonPath α e₁ e₂ → MonPath α e₂ e₃ → MonPath α e₁ e₃
  | symm {e₁ e₂ : MonExpr α} : MonPath α e₁ e₂ → MonPath α e₂ e₁

namespace MonPath

variable {α : Type u}

/-- Linked words have the same atoms. -/
theorem atoms_preserved {e₁ e₂ : MonExpr α} (p : MonPath α e₁ e₂) :
    e₁.atoms = e₂.atoms := by
  induction p with
  | refl _ => rfl
  | step s => exact s.atoms_preserved
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | symm _ ih => exact ih.symm

/-- The associator, from right nesting to left nesting. -/
theorem assocFwd (a b c : MonExpr α) :
    MonPath α (MonExpr.tensor a (MonExpr.tensor b c))
             (MonExpr.tensor (MonExpr.tensor a b) c) :=
  step (MonStep.assoc_fwd a b c)

/-- The associator, from left nesting to right nesting. -/
theorem assocBwd (a b c : MonExpr α) :
    MonPath α (MonExpr.tensor (MonExpr.tensor a b) c)
             (MonExpr.tensor a (MonExpr.tensor b c)) :=
  step (MonStep.assoc_bwd a b c)

/-- The left unitor. -/
theorem leftUnit (a : MonExpr α) :
    MonPath α (MonExpr.tensor MonExpr.unit a) a :=
  step (MonStep.left_unitor a)

/-- The inverse left unitor. -/
theorem leftUnitInv (a : MonExpr α) :
    MonPath α a (MonExpr.tensor MonExpr.unit a) :=
  step (MonStep.left_unitor_inv a)

/-- The right unitor. -/
theorem rightUnit (a : MonExpr α) :
    MonPath α (MonExpr.tensor a MonExpr.unit) a :=
  step (MonStep.right_unitor a)

/-- The inverse right unitor. -/
theorem rightUnitInv (a : MonExpr α) :
    MonPath α a (MonExpr.tensor a MonExpr.unit) :=
  step (MonStep.right_unitor_inv a)

/-- A link between left factors gives a link between tensor products. -/
theorem congLeft {a a' : MonExpr α} (b : MonExpr α)
    (p : MonPath α a a') : MonPath α (MonExpr.tensor a b) (MonExpr.tensor a' b) := by
  induction p with
  | refl _ => exact refl _
  | step s => exact step (MonStep.tensor_cong_left b s)
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | symm _ ih => exact symm ih

/-- A link between right factors gives a link between tensor products. -/
theorem congRight (a : MonExpr α) {b b' : MonExpr α}
    (p : MonPath α b b') : MonPath α (MonExpr.tensor a b) (MonExpr.tensor a b') := by
  induction p with
  | refl _ => exact refl _
  | step s => exact step (MonStep.tensor_cong_right a s)
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | symm _ ih => exact symm ih

/-- Links on both factors give a link between tensor products. -/
theorem congBoth {a a' b b' : MonExpr α}
    (p : MonPath α a a') (q : MonPath α b b') :
    MonPath α (MonExpr.tensor a b) (MonExpr.tensor a' b') :=
  trans (congLeft b p) (congRight a' q)

/-- A right-nested word splits off its first atom. For `xs = []` this is the
    right unitor, because `ofList [a]` is `atom a`. -/
theorem ofList_cons (a : α) (xs : List α) :
    MonPath α (MonExpr.ofList (a :: xs))
      (MonExpr.tensor (MonExpr.atom a) (MonExpr.ofList xs)) := by
  cases xs with
  | nil => exact rightUnitInv _
  | cons b rest => exact refl _

/-- The tensor product of two right-nested words is linked to the right-nested
    word on the concatenation. -/
theorem ofList_append (xs ys : List α) :
    MonPath α (MonExpr.tensor (MonExpr.ofList xs) (MonExpr.ofList ys))
      (MonExpr.ofList (xs ++ ys)) := by
  induction xs with
  | nil => exact leftUnit _
  | cons a xs ih =>
    exact trans (congLeft _ (ofList_cons a xs))
      (trans (assocBwd _ _ _)
        (trans (congRight _ ih) (symm (ofList_cons a (xs ++ ys)))))

/-- Every word is linked to its normal form. -/
theorem to_normalize (e : MonExpr α) : MonPath α e e.normalize := by
  induction e with
  | unit => exact refl _
  | atom a => exact refl _
  | tensor l r ihl ihr =>
    exact trans (congBoth ihl ihr) (ofList_append l.atoms r.atoms)

end MonPath

/-- Two words are linked exactly when they have the same atoms. -/
theorem nonempty_path_iff {α : Type u} {e₁ e₂ : MonExpr α} :
    MonPath α e₁ e₂ ↔ e₁.atoms = e₂.atoms := by
  refine ⟨MonPath.atoms_preserved, fun h => ?_⟩
  have h₂ : MonPath α e₂ e₁.normalize := by
    rw [MonExpr.normalize_eq_of_atoms_eq h]
    exact MonPath.to_normalize e₂
  exact MonPath.trans (MonPath.to_normalize e₁) (MonPath.symm h₂)

/-- Whether two words are linked is decidable. -/
instance monPathDecidable {α : Type u} [DecidableEq α] (e₁ e₂ : MonExpr α) :
    Decidable (MonPath α e₁ e₂) :=
  decidable_of_iff _ nonempty_path_iff.symm

/-! ## Equality in the free monoid -/

/-- Two expressions denote the same element of the free monoid. -/
def SemEq {α : Type u} (e₁ e₂ : MonExpr α) : Prop :=
  e₁.atoms = e₂.atoms

theorem SemEq.rfl {α : Type u} {e : MonExpr α} : SemEq e e := Eq.refl _

theorem SemEq.symm' {α : Type u} {e₁ e₂ : MonExpr α}
    (h : SemEq e₁ e₂) : SemEq e₂ e₁ := Eq.symm h

theorem SemEq.trans' {α : Type u} {e₁ e₂ e₃ : MonExpr α}
    (h₁ : SemEq e₁ e₂) (h₂ : SemEq e₂ e₃) : SemEq e₁ e₃ := h₁.trans h₂

theorem MonStep.semEq {α : Type u} {e₁ e₂ : MonExpr α}
    (s : MonStep α e₁ e₂) : SemEq e₁ e₂ := s.atoms_preserved

theorem MonPath.semEq {α : Type u} {e₁ e₂ : MonExpr α}
    (p : MonPath α e₁ e₂) : SemEq e₁ e₂ := p.atoms_preserved

/-- Linked words have the same normal form. -/
theorem normalize_eq_of_path {α : Type u} {e₁ e₂ : MonExpr α}
    (p : MonPath α e₁ e₂) : e₁.normalize = e₂.normalize :=
  MonExpr.normalize_eq_of_atoms_eq p.atoms_preserved

/-- The computational path between the two normal forms given by a link. -/
noncomputable def MonPath.normalFormPath {α : Type u} {e₁ e₂ : MonExpr α}
    (p : MonPath α e₁ e₂) : Path e₁.normalize e₂.normalize :=
  Path.stepChain (normalize_eq_of_path p)

/-! ## Braided monoidal structure -/

/-- A structural move or a braiding, possibly inside a tensor product. -/
inductive BraidStep (α : Type u) : MonExpr α → MonExpr α → Type (u + 1) where
  | ofMon {e₁ e₂ : MonExpr α} : MonStep α e₁ e₂ → BraidStep α e₁ e₂
  | braid (a b : MonExpr α) :
      BraidStep α (MonExpr.tensor a b) (MonExpr.tensor b a)
  | braid_cong_left {a a' : MonExpr α} (b : MonExpr α) :
      BraidStep α a a' →
      BraidStep α (MonExpr.tensor a b) (MonExpr.tensor a' b)
  | braid_cong_right (a : MonExpr α) {b b' : MonExpr α} :
      BraidStep α b b' →
      BraidStep α (MonExpr.tensor a b) (MonExpr.tensor a b')

/-- A braiding step permutes the atoms. -/
theorem BraidStep.atoms_perm {α : Type u} {e₁ e₂ : MonExpr α}
    (s : BraidStep α e₁ e₂) : e₁.atoms.Perm e₂.atoms := by
  induction s with
  | ofMon s => exact List.Perm.of_eq s.atoms_preserved
  | braid a b => exact List.perm_append_comm
  | braid_cong_left b _ ih => exact ih.append_right _
  | braid_cong_right a _ ih => exact ih.append_left _

/-- Two words are linked by a chain of braided moves and their inverses. -/
inductive BraidPath (α : Type u) : MonExpr α → MonExpr α → Prop where
  | refl (e : MonExpr α) : BraidPath α e e
  | step {e₁ e₂ : MonExpr α} : BraidStep α e₁ e₂ → BraidPath α e₁ e₂
  | trans {e₁ e₂ e₃ : MonExpr α} :
      BraidPath α e₁ e₂ → BraidPath α e₂ e₃ → BraidPath α e₁ e₃
  | symm {e₁ e₂ : MonExpr α} : BraidPath α e₁ e₂ → BraidPath α e₂ e₁

namespace BraidPath

variable {α : Type u}

/-- The braiding. -/
theorem braidSwap (a b : MonExpr α) :
    BraidPath α (MonExpr.tensor a b) (MonExpr.tensor b a) :=
  step (BraidStep.braid a b)

/-- A monoidal link is a braided link. -/
theorem ofMonPath {e₁ e₂ : MonExpr α} (p : MonPath α e₁ e₂) : BraidPath α e₁ e₂ := by
  induction p with
  | refl e => exact refl e
  | step s => exact step (BraidStep.ofMon s)
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | symm _ ih => exact symm ih

/-- A link between left factors gives a link between tensor products. -/
theorem congLeft {a a' : MonExpr α} (b : MonExpr α)
    (p : BraidPath α a a') :
    BraidPath α (MonExpr.tensor a b) (MonExpr.tensor a' b) := by
  induction p with
  | refl _ => exact refl _
  | step s => exact step (BraidStep.braid_cong_left b s)
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | symm _ ih => exact symm ih

/-- A link between right factors gives a link between tensor products. -/
theorem congRight (a : MonExpr α) {b b' : MonExpr α}
    (p : BraidPath α b b') :
    BraidPath α (MonExpr.tensor a b) (MonExpr.tensor a b') := by
  induction p with
  | refl _ => exact refl _
  | step s => exact step (BraidStep.braid_cong_right a s)
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | symm _ ih => exact symm ih

/-- A braided link permutes the atoms. -/
theorem atoms_perm {e₁ e₂ : MonExpr α} (p : BraidPath α e₁ e₂) :
    e₁.atoms.Perm e₂.atoms := by
  induction p with
  | refl _ => exact List.Perm.refl _
  | step s => exact s.atoms_perm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | symm _ ih => exact ih.symm

/-- Words linked by a braided path have the same number of atoms. -/
theorem length_atoms_eq {e₁ e₂ : MonExpr α} (p : BraidPath α e₁ e₂) :
    e₁.atoms.length = e₂.atoms.length :=
  p.atoms_perm.length_eq

/-- Right-nested words on permuted lists are linked. -/
theorem ofList_of_perm {xs ys : List α} (h : xs.Perm ys) :
    BraidPath α (MonExpr.ofList xs) (MonExpr.ofList ys) := by
  induction h with
  | nil => exact refl _
  | cons a _ ih =>
    exact trans (ofMonPath (MonPath.ofList_cons a _))
      (trans (congRight _ ih) (symm (ofMonPath (MonPath.ofList_cons a _))))
  | swap x y l =>
    -- split off both letters, reassociate, braid them, and go back
    have split : ∀ a b : α, BraidPath α (MonExpr.ofList (a :: b :: l))
        (MonExpr.tensor (MonExpr.tensor (MonExpr.atom a) (MonExpr.atom b))
          (MonExpr.ofList l)) := fun a b =>
      ofMonPath (MonPath.trans (MonPath.ofList_cons a (b :: l))
        (MonPath.trans (MonPath.congRight _ (MonPath.ofList_cons b l))
          (MonPath.assocFwd _ _ _)))
    exact trans (split y x)
      (trans (congLeft _ (braidSwap _ _)) (symm (split x y)))
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂

end BraidPath

/-- Two words are linked by a braided path exactly when the atoms of one are a
    permutation of the atoms of the other. -/
theorem braidPath_iff {α : Type u} {e₁ e₂ : MonExpr α} :
    BraidPath α e₁ e₂ ↔ e₁.atoms.Perm e₂.atoms :=
  ⟨BraidPath.atoms_perm, fun h =>
    BraidPath.trans (BraidPath.ofMonPath (MonPath.to_normalize e₁))
      (BraidPath.trans (BraidPath.ofList_of_perm h)
        (BraidPath.symm (BraidPath.ofMonPath (MonPath.to_normalize e₂))))⟩

/-- Whether two words are linked by a braided path is decidable. -/
instance braidPathDecidable {α : Type u} [DecidableEq α] (e₁ e₂ : MonExpr α) :
    Decidable (BraidPath α e₁ e₂) :=
  decidable_of_iff _ braidPath_iff.symm

/-! ## Decidability -/

section Decidability

variable {α : Type u} [DecidableEq α]

/-- SemEq is decidable. -/
instance semEqDecidable (e₁ e₂ : MonExpr α) : Decidable (SemEq e₁ e₂) :=
  inferInstanceAs (Decidable (e₁.atoms = e₂.atoms))

omit [DecidableEq α] in
/-- Two expressions are semantically equivalent iff they have the same normal form. -/
theorem semEq_iff_normalize_eq (e₁ e₂ : MonExpr α) :
    SemEq e₁ e₂ ↔ e₁.normalize = e₂.normalize := by
  constructor
  · intro h; exact MonExpr.normalize_eq_of_atoms_eq h
  · intro h
    show e₁.atoms = e₂.atoms
    have h₁ := MonExpr.atoms_ofList e₁.atoms
    have h₂ := MonExpr.atoms_ofList e₂.atoms
    rw [← h₁, ← h₂]
    simp [MonExpr.normalize] at h
    rw [h]

end Decidability

/-! ## Normal forms of small words -/

section Normalization

variable {α : Type u}

theorem normalize_unit : (MonExpr.unit : MonExpr α).normalize = MonExpr.unit := rfl
theorem normalize_atom (a : α) : (MonExpr.atom a).normalize = MonExpr.atom a := rfl

theorem normalize_left_unit (a : MonExpr α) :
    (MonExpr.tensor MonExpr.unit a).normalize = a.normalize := by
  simp [MonExpr.normalize, MonExpr.atoms]

theorem normalize_right_unit (a : MonExpr α) :
    (MonExpr.tensor a MonExpr.unit).normalize = a.normalize := by
  simp [MonExpr.normalize, MonExpr.atoms]

theorem normalize_assoc (a b c : MonExpr α) :
    (MonExpr.tensor a (MonExpr.tensor b c)).normalize =
    (MonExpr.tensor (MonExpr.tensor a b) c).normalize := by
  simp [MonExpr.normalize, MonExpr.atoms, List.append_assoc]

end Normalization

/-! ## Change of atoms -/

section FunctorCoherence

variable {α β : Type u}

/-- A monoidal functor on expressions. -/
def mapExpr (f : α → β) : MonExpr α → MonExpr β
  | MonExpr.unit => MonExpr.unit
  | MonExpr.atom a => MonExpr.atom (f a)
  | MonExpr.tensor l r => MonExpr.tensor (mapExpr f l) (mapExpr f r)

theorem mapExpr_atoms (f : α → β) (e : MonExpr α) :
    (mapExpr f e).atoms = e.atoms.map f := by
  induction e with
  | unit => rfl
  | atom a => rfl
  | tensor l r ihl ihr => simp [mapExpr, MonExpr.atoms, ihl, ihr, List.map_append]

theorem mapExpr_normalize (f : α → β) (e : MonExpr α) :
    (mapExpr f e).normalize = mapExpr f (e.normalize) := by
  simp [MonExpr.normalize, mapExpr_atoms]
  induction e.atoms with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp [MonExpr.ofList, mapExpr, List.map]
      exact ih

theorem mapExpr_semEq (f : α → β) {e₁ e₂ : MonExpr α}
    (h : SemEq e₁ e₂) : SemEq (mapExpr f e₁) (mapExpr f e₂) := by
  show (mapExpr f e₁).atoms = (mapExpr f e₂).atoms
  rw [mapExpr_atoms, mapExpr_atoms, h]

theorem functor_coherence (f : α → β) {e₁ e₂ : MonExpr α}
    (p : MonPath α e₁ e₂) :
    (mapExpr f e₁).atoms = (mapExpr f e₂).atoms :=
  mapExpr_semEq f p.semEq

end FunctorCoherence

/-! ## Examples -/

section Examples

/-- Monoidal expressions with natural numbers as atoms. -/
abbrev NExpr := MonExpr Nat

/-- The example `(1 ⊗ 2) ⊗ 3`. -/
def ex_left : NExpr :=
  MonExpr.tensor (MonExpr.tensor (MonExpr.atom 1) (MonExpr.atom 2)) (MonExpr.atom 3)

/-- The example `1 ⊗ (2 ⊗ 3)`. -/
def ex_right : NExpr :=
  MonExpr.tensor (MonExpr.atom 1) (MonExpr.tensor (MonExpr.atom 2) (MonExpr.atom 3))

theorem ex_atoms_eq : ex_left.atoms = ex_right.atoms := rfl
theorem ex_normalize_eq : ex_left.normalize = ex_right.normalize := rfl

theorem ex_path : MonPath Nat ex_left ex_right :=
  MonPath.assocBwd (MonExpr.atom 1) (MonExpr.atom 2) (MonExpr.atom 3)

/-- Swapping two different atoms needs the braiding. -/
theorem ex_swap_braided_only :
    BraidPath Nat (.tensor (.atom 1) (.atom 2)) (.tensor (.atom 2) (.atom 1)) ∧
      ¬ MonPath Nat (.tensor (.atom 1) (.atom 2)) (.tensor (.atom 2) (.atom 1)) :=
  ⟨BraidPath.braidSwap _ _, by decide⟩

end Examples

end MonoidalCoherence
end ComputationalPaths
