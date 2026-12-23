/-
# Monoid Theory of Computational Paths (Deepened)

Path-native monoid structure: all algebraic witnesses carried as `Path`,
Green's relations, free monoid constructions, homomorphism composition,
and the word problem of a presentation: two words are equivalent when a
finite chain of relations, used in either direction, joins them.  Words are lists of
any numbers, so the letters aren't limited to the generators that a presentation counts.
-/

import ComputationalPaths.Path.Basic

namespace ComputationalPaths.Path.Algebra.MonoidPathPaths

open ComputationalPaths.Path

universe u v

variable {A : Type u} {B : Type v}

/-! ## Path-native Monoid -/

/-- A monoid whose laws are witnessed by `Path` rather than bare `=`. -/
structure PathMonoid (M : Type u) where
  e   : M
  mul : M → M → M
  mul_assoc_path : ∀ x y z : M, Path (mul (mul x y) z) (mul x (mul y z))
  mul_one_path   : ∀ x : M, Path (mul x e) x
  one_mul_path   : ∀ x : M, Path (mul e x) x

/-! ## Core path combinators from monoid laws -/

/-- Associativity path, direct from structure. -/
noncomputable def assoc_path (PM : PathMonoid A) (x y z : A) :
    Path (PM.mul (PM.mul x y) z) (PM.mul x (PM.mul y z)) :=
  PM.mul_assoc_path x y z

/-- Right identity path. -/
noncomputable def right_id_path (PM : PathMonoid A) (x : A) :
    Path (PM.mul x PM.e) x :=
  PM.mul_one_path x

/-- Left identity path. -/
noncomputable def left_id_path (PM : PathMonoid A) (x : A) :
    Path (PM.mul PM.e x) x :=
  PM.one_mul_path x

/-- Inverse of associativity: re-bracket right to left. -/
noncomputable def assoc_path_inv (PM : PathMonoid A) (x y z : A) :
    Path (PM.mul x (PM.mul y z)) (PM.mul (PM.mul x y) z) :=
  Path.symm (PM.mul_assoc_path x y z)

/-- Inverse of right identity. -/
noncomputable def right_id_path_inv (PM : PathMonoid A) (x : A) :
    Path x (PM.mul x PM.e) :=
  Path.symm (PM.mul_one_path x)

/-- Inverse of left identity. -/
noncomputable def left_id_path_inv (PM : PathMonoid A) (x : A) :
    Path x (PM.mul PM.e x) :=
  Path.symm (PM.one_mul_path x)

/-! ## Free Monoid on `List A` -/

/-- Free monoid on `List A`: all laws witnessed by zero-step paths. -/
noncomputable def FreeMonoid (A : Type u) : PathMonoid (List A) where
  e := []
  mul := List.append
  mul_assoc_path x y z := { steps := [], proof := List.append_assoc x y z }
  mul_one_path x := { steps := [], proof := List.append_nil x }
  one_mul_path x := { steps := [], proof := List.nil_append x }

/-- Free monoid concatenation is associative (path witness). -/
noncomputable def free_assoc (x y z : List A) :
    Path ((x ++ y) ++ z) (x ++ (y ++ z)) :=
  (FreeMonoid A).mul_assoc_path x y z

/-- Free monoid right identity (path witness). -/
noncomputable def free_nil_right (x : List A) : Path (x ++ []) x :=
  (FreeMonoid A).mul_one_path x

/-- Free monoid left identity (path witness). -/
noncomputable def free_nil_left (x : List A) : Path ([] ++ x) x :=
  (FreeMonoid A).one_mul_path x

/-- Symmetry of free monoid associativity. -/
noncomputable def free_assoc_symm (x y z : List A) :
    Path (x ++ (y ++ z)) ((x ++ y) ++ z) :=
  Path.symm (free_assoc x y z)

/-! ## Four-fold associativity pentagon -/

/-- Pentagon left route: ((w·x)·y)·z → (w·x)·(y·z) → w·(x·(y·z)). -/
noncomputable def pentagon_left (PM : PathMonoid A) (w x y z : A) :
    Path (PM.mul (PM.mul (PM.mul w x) y) z)
         (PM.mul w (PM.mul x (PM.mul y z))) :=
  Path.trans
    (PM.mul_assoc_path (PM.mul w x) y z)
    (PM.mul_assoc_path w x (PM.mul y z))

/-- Pentagon right route: ((w·x)·y)·z → (w·(x·y))·z → w·((x·y)·z) → w·(x·(y·z)). -/
noncomputable def pentagon_right (PM : PathMonoid A) (w x y z : A) :
    Path (PM.mul (PM.mul (PM.mul w x) y) z)
         (PM.mul w (PM.mul x (PM.mul y z))) :=
  Path.trans
    (Path.congrArg (PM.mul · z) (PM.mul_assoc_path w x y))
    (Path.trans (PM.mul_assoc_path w (PM.mul x y) z)
      (Path.congrArg (PM.mul w) (PM.mul_assoc_path x y z)))

/-! ## Monoid Homomorphisms (Path-native) -/

/-- A monoid homomorphism with Path witnesses. -/
structure PathMonoidHom (PM₁ : PathMonoid A) (PM₂ : PathMonoid B) where
  toFun : A → B
  map_mul_path : ∀ x y : A, Path (toFun (PM₁.mul x y)) (PM₂.mul (toFun x) (toFun y))
  map_one_path : Path (toFun PM₁.e) PM₂.e

/-- Homomorphism preserves multiplication. -/
noncomputable def hom_mul {PM₁ : PathMonoid A} {PM₂ : PathMonoid B}
    (f : PathMonoidHom PM₁ PM₂) (x y : A) :
    Path (f.toFun (PM₁.mul x y)) (PM₂.mul (f.toFun x) (f.toFun y)) :=
  f.map_mul_path x y

/-- Homomorphism preserves identity. -/
noncomputable def hom_one {PM₁ : PathMonoid A} {PM₂ : PathMonoid B}
    (f : PathMonoidHom PM₁ PM₂) :
    Path (f.toFun PM₁.e) PM₂.e :=
  f.map_one_path

/-- Identity homomorphism. -/
noncomputable def idHom (PM : PathMonoid A) : PathMonoidHom PM PM where
  toFun := id
  map_mul_path _ _ := Path.refl _
  map_one_path := Path.refl _

/-- Identity homomorphism acts as identity. -/
theorem idHom_apply (PM : PathMonoid A) (x : A) :
    (idHom PM).toFun x = x := rfl

/-- Composition of monoid homomorphisms. -/
noncomputable def compHom {A B C : Type u} {PM₁ : PathMonoid A} {PM₂ : PathMonoid B} {PM₃ : PathMonoid C}
    (f : PathMonoidHom PM₁ PM₂) (g : PathMonoidHom PM₂ PM₃) :
    PathMonoidHom PM₁ PM₃ where
  toFun x := g.toFun (f.toFun x)
  map_mul_path x y :=
    Path.trans
      (Path.congrArg g.toFun (f.map_mul_path x y))
      (g.map_mul_path (f.toFun x) (f.toFun y))
  map_one_path :=
    Path.trans
      (Path.congrArg g.toFun f.map_one_path)
      g.map_one_path

/-- Composition with identity on the left. -/
theorem compHom_id_left {A B : Type u} {PM₁ : PathMonoid A} {PM₂ : PathMonoid B}
    (f : PathMonoidHom PM₁ PM₂) :
    (compHom (idHom PM₁) f).toFun = f.toFun := rfl

/-- Composition with identity on the right. -/
theorem compHom_id_right {A B : Type u} {PM₁ : PathMonoid A} {PM₂ : PathMonoid B}
    (f : PathMonoidHom PM₁ PM₂) :
    (compHom f (idHom PM₂)).toFun = f.toFun := rfl

/-! ## Presentations and Word Problem -/

/-- A monoid presentation: generators and relations as pairs of words.  A word is a
list of numbers.  `numGens` only records how many generators are meant: neither the
relations nor the words below are limited to letters under it. -/
structure Presentation where
  numGens  : Nat
  relations : List (List Nat × List Nat)

abbrev Word := List Nat

/-- Rewrite step in a presentation. -/
inductive RewriteStep (P : Presentation) : Word → Word → Type where
  | apply_rel : (idx : Fin P.relations.length) →
      (prefix_ suffix_ : Word) →
      RewriteStep P
        (prefix_ ++ (P.relations.get idx).1 ++ suffix_)
        (prefix_ ++ (P.relations.get idx).2 ++ suffix_)

/-- Two words are equivalent in a presentation when a finite chain of relations, each
used inside a word and in either direction, joins them.  This is the reflexive,
symmetric and transitive closure of `RewriteStep P`.

The classes are the elements of the monoid that has every natural number as a generator
and the relations of `P`; `numGens` isn't used.  If the relations only use letters below
`numGens`, the words in these letters form whole classes (`WordEquiv.usesGens_iff`), and
these classes are the elements of the monoid that `P` presents. -/
inductive WordEquiv (P : Presentation) : Word → Word → Prop where
  | step {w₁ w₂ : Word} : RewriteStep P w₁ w₂ → WordEquiv P w₁ w₂
  | refl (w : Word) : WordEquiv P w w
  | symm {w₁ w₂ : Word} : WordEquiv P w₁ w₂ → WordEquiv P w₂ w₁
  | trans {w₁ w₂ w₃ : Word} : WordEquiv P w₁ w₂ → WordEquiv P w₂ w₃ → WordEquiv P w₁ w₃

/-- Reflexivity of word equivalence. -/
theorem word_equiv_refl (P : Presentation) (w : Word) :
    WordEquiv P w w :=
  .refl w

/-- Symmetry of word equivalence. -/
theorem word_equiv_symm (P : Presentation) (w₁ w₂ : Word)
    (h : WordEquiv P w₁ w₂) : WordEquiv P w₂ w₁ :=
  .symm h

/-- Transitivity of word equivalence. -/
theorem word_equiv_trans (P : Presentation) (w₁ w₂ w₃ : Word)
    (h₁ : WordEquiv P w₁ w₂) (h₂ : WordEquiv P w₂ w₃) :
    WordEquiv P w₁ w₃ :=
  .trans h₁ h₂

/-- The value of a word in a monoid, for given values of the letters. -/
def wordEval (PM : PathMonoid A) (g : Nat → A) : Word → A
  | [] => PM.e
  | n :: w => PM.mul (g n) (wordEval PM g w)

/-- The value of a word is multiplicative. -/
theorem wordEval_append (PM : PathMonoid A) (g : Nat → A) (v w : Word) :
    wordEval PM g (v ++ w) = PM.mul (wordEval PM g v) (wordEval PM g w) := by
  induction v with
  | nil => exact (PM.one_mul_path _).toEq.symm
  | cons n v ih =>
    show PM.mul (g n) (wordEval PM g (v ++ w)) = PM.mul (PM.mul (g n) (wordEval PM g v)) _
    rw [ih]
    exact (PM.mul_assoc_path _ _ _).toEq.symm

/-- If the relations hold in a monoid, then equivalent words have the same value there. -/
theorem word_equiv_eval (P : Presentation) (PM : PathMonoid A) (g : Nat → A)
    (hrel : ∀ r ∈ P.relations, wordEval PM g r.1 = wordEval PM g r.2)
    {w₁ w₂ : Word} (h : WordEquiv P w₁ w₂) :
    wordEval PM g w₁ = wordEval PM g w₂ := by
  induction h with
  | step s =>
    cases s with
    | apply_rel idx p s =>
      simp only [wordEval_append]
      rw [hrel _ (List.get_mem _ _)]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- All letters of a word are generators that the presentation counts. -/
def UsesGens (P : Presentation) (w : Word) : Prop :=
  ∀ n ∈ w, n < P.numGens

/-- If the relations only use the generators of the presentation, then a word that is
equivalent to a word in these generators is one too. -/
theorem WordEquiv.usesGens_iff {P : Presentation}
    (hP : ∀ r ∈ P.relations, UsesGens P r.1 ∧ UsesGens P r.2)
    {w₁ w₂ : Word} (h : WordEquiv P w₁ w₂) : UsesGens P w₁ ↔ UsesGens P w₂ := by
  induction h with
  | step s =>
    cases s with
    | apply_rel idx p s =>
      have hr := hP _ (List.get_mem P.relations idx)
      constructor <;> intro hw n hn <;> simp only [List.mem_append] at hn
      · rcases hn with (hn | hn) | hn
        · exact hw n (by simp [hn])
        · exact hr.2 n hn
        · exact hw n (by simp [hn])
      · rcases hn with (hn | hn) | hn
        · exact hw n (by simp [hn])
        · exact hr.1 n hn
        · exact hw n (by simp [hn])
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The presentation without generators presents the monoid with one element, but `[0]`
isn't equivalent to the empty word: its letter isn't a generator. -/
theorem no_gens_letter_not_equiv_nil : ¬ WordEquiv ⟨0, []⟩ [] [0] := by
  intro h
  have h' := (h.usesGens_iff (by simp)).1 (by simp [UsesGens])
  exact absurd (h' 0 (by simp)) (Nat.not_lt_zero 0)

/-- Two generators `a = 0` and `b = 1` with the relation `ab = ba`. -/
def commPresentation : Presentation where
  numGens := 2
  relations := [([0, 1], [1, 0])]

/-- `ab` and `ba` are equivalent, although they are different words. -/
theorem comm_ab_equiv_ba : WordEquiv commPresentation [0, 1] [1, 0] :=
  .step (.apply_rel (P := commPresentation) ⟨0, Nat.zero_lt_one⟩ [] [])

/-- The natural numbers under addition. -/
noncomputable def natAddMonoid : PathMonoid Nat where
  e := 0
  mul := (· + ·)
  mul_assoc_path x y z := { steps := [], proof := Nat.add_assoc x y z }
  mul_one_path x := { steps := [], proof := Nat.add_zero x }
  one_mul_path x := { steps := [], proof := Nat.zero_add x }

/-- `a` and `b` are not equivalent: counting the letters `b` tells them apart. -/
theorem comm_a_not_equiv_b : ¬ WordEquiv commPresentation [0] [1] := by
  intro h
  have h' := word_equiv_eval commPresentation natAddMonoid (fun n => n)
    (by intro r hr; simp [commPresentation] at hr; subst hr; simp [wordEval, natAddMonoid]) h
  simp [wordEval, natAddMonoid] at h'

/-! ## Green's Relations -/

/-- Right ideal membership (propositional). -/
noncomputable def InRightIdeal (PM : PathMonoid A) (a b : A) : Prop :=
  ∃ s : A, a = PM.mul b s

/-- Left ideal membership (propositional). -/
noncomputable def InLeftIdeal (PM : PathMonoid A) (a b : A) : Prop :=
  ∃ s : A, a = PM.mul s b

/-- Two-sided ideal membership. -/
noncomputable def InIdeal (PM : PathMonoid A) (a b : A) : Prop :=
  ∃ s t : A, a = PM.mul s (PM.mul b t)

/-- Green's R-relation. -/
noncomputable def GreenR (PM : PathMonoid A) (a b : A) : Prop :=
  InRightIdeal PM a b ∧ InRightIdeal PM b a

/-- Green's L-relation. -/
noncomputable def GreenL (PM : PathMonoid A) (a b : A) : Prop :=
  InLeftIdeal PM a b ∧ InLeftIdeal PM b a

/-- Green's J-relation. -/
noncomputable def GreenJ (PM : PathMonoid A) (a b : A) : Prop :=
  InIdeal PM a b ∧ InIdeal PM b a

/-- Green's H-relation: intersection of R and L. -/
noncomputable def GreenH (PM : PathMonoid A) (a b : A) : Prop :=
  GreenR PM a b ∧ GreenL PM a b

/-- Green's D-relation: composition of L and R. -/
noncomputable def GreenD (PM : PathMonoid A) (a b : A) : Prop :=
  ∃ c : A, GreenL PM a c ∧ GreenR PM c b

/-- R is reflexive (using right identity path). -/
theorem greenR_refl (PM : PathMonoid A) (a : A) : GreenR PM a a :=
  ⟨⟨PM.e, (PM.mul_one_path a).toEq.symm⟩,
   ⟨PM.e, (PM.mul_one_path a).toEq.symm⟩⟩

/-- L is reflexive (using left identity path). -/
theorem greenL_refl (PM : PathMonoid A) (a : A) : GreenL PM a a :=
  ⟨⟨PM.e, (PM.one_mul_path a).toEq.symm⟩,
   ⟨PM.e, (PM.one_mul_path a).toEq.symm⟩⟩

/-- R is symmetric. -/
theorem greenR_symm (PM : PathMonoid A) (a b : A) :
    GreenR PM a b → GreenR PM b a := fun ⟨h1, h2⟩ => ⟨h2, h1⟩

/-- L is symmetric. -/
theorem greenL_symm (PM : PathMonoid A) (a b : A) :
    GreenL PM a b → GreenL PM b a := fun ⟨h1, h2⟩ => ⟨h2, h1⟩

/-- J is symmetric. -/
theorem greenJ_symm (PM : PathMonoid A) (a b : A) :
    GreenJ PM a b → GreenJ PM b a := fun ⟨h1, h2⟩ => ⟨h2, h1⟩

/-- H is symmetric. -/
theorem greenH_symm (PM : PathMonoid A) (a b : A) :
    GreenH PM a b → GreenH PM b a :=
  fun ⟨hr, hl⟩ => ⟨greenR_symm PM a b hr, greenL_symm PM a b hl⟩

/-- H refines R. -/
theorem greenH_implies_R (PM : PathMonoid A) (a b : A) :
    GreenH PM a b → GreenR PM a b := fun ⟨hr, _⟩ => hr

/-- H refines L. -/
theorem greenH_implies_L (PM : PathMonoid A) (a b : A) :
    GreenH PM a b → GreenL PM a b := fun ⟨_, hl⟩ => hl

/-- D is reflexive. -/
theorem greenD_refl (PM : PathMonoid A) (a : A) : GreenD PM a a :=
  ⟨a, greenL_refl PM a, greenR_refl PM a⟩

/-- Path witnessing R-reflexivity via right identity inversion. -/
noncomputable def greenR_refl_path (PM : PathMonoid A) (a : A) :
    Path a (PM.mul a PM.e) :=
  Path.symm (PM.mul_one_path a)

/-! ## Identity element path properties -/

/-- `e * e = e` via left identity. -/
noncomputable def identity_idempotent (PM : PathMonoid A) :
    Path (PM.mul PM.e PM.e) PM.e :=
  PM.one_mul_path PM.e

/-- `e * e = e` alternatively via right identity. -/
noncomputable def identity_idempotent' (PM : PathMonoid A) :
    Path (PM.mul PM.e PM.e) PM.e :=
  PM.mul_one_path PM.e

/-- Two routes to idempotency agree at the propositional level. -/
theorem identity_idempotent_agree (PM : PathMonoid A) :
    (identity_idempotent PM).toEq = (identity_idempotent' PM).toEq := by
  rfl

/-- `(x * e) * y → x * y` by congruence on right identity. -/
noncomputable def mul_one_cancel (PM : PathMonoid A) (x y : A) :
    Path (PM.mul (PM.mul x PM.e) y) (PM.mul x y) :=
  Path.congrArg (PM.mul · y) (PM.mul_one_path x)

/-- `x * (e * y) → x * y` by congruence on left identity. -/
noncomputable def one_mul_cancel (PM : PathMonoid A) (x y : A) :
    Path (PM.mul x (PM.mul PM.e y)) (PM.mul x y) :=
  Path.congrArg (PM.mul x) (PM.one_mul_path y)

/-- Naturality: right identity commutes with left multiplication. -/
noncomputable def right_id_naturality (PM : PathMonoid A) (x y : A) :
    Path (PM.mul x (PM.mul y PM.e)) (PM.mul x y) :=
  Path.congrArg (PM.mul x) (PM.mul_one_path y)

/-- J is reflexive. -/
theorem greenJ_refl (PM : PathMonoid A) (a : A) : GreenJ PM a a :=
  ⟨⟨PM.e, PM.e, (Path.trans (PM.one_mul_path (PM.mul a PM.e))
                              (PM.mul_one_path a)).toEq.symm⟩,
   ⟨PM.e, PM.e, (Path.trans (PM.one_mul_path (PM.mul a PM.e))
                              (PM.mul_one_path a)).toEq.symm⟩⟩

end ComputationalPaths.Path.Algebra.MonoidPathPaths
