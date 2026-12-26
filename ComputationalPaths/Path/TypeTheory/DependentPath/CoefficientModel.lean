/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ChainModel
import Mathlib.Algebra.GroupWithZero.Action.Pi

/-!
# A model with coefficients that follow the loops

The chain model gives each relation a weight in an abelian group `K`, but it forgets the loops of
the base.  So it cannot see at which place a relation is used.  In this model a group `H` acts on
`K`, and each edge has a *holonomy* in `H`.  A path that comes after `p` has its weight moved by
the holonomy of `p`.

A type has two layers.

* The first layer is a groupoid, as in the groupoid model.  Points and arrows are families of
  elements of `H`.  An arrow `α` from `a` ends at `tgt φ α a`, where `φ` is the arrow of the
  environment.  Points of an identity type are arrows, and its own arrows are trivial.
* The second layer is an additive map over each point, the differential `D` of the chain model.
  An arrow moves values by its multiplier `m φ α`, against its direction.

`eval` interprets raw expressions.  Two laws hold for all raw expressions: transport along a
composite is the composite of the transports (`lawful`), and substitution is composition with the
map that the substitution gives (`pull_subst`).  `CoefficientSound.lean` proves soundness for
derivable judgements.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G}
variable {H K : Type u} [Group H] [AddCommGroup K] [DistribMulAction H K]

namespace Coef

open Chain (Val Env pair fst snd push pop)

/-! ## Values and environments -/

@[simp] theorem fst_mul (x y : Val H) : fst (x * y) = fst x * fst y := rfl

@[simp] theorem snd_mul (x y : Val H) : snd (x * y) = snd x * snd y := rfl

@[simp] theorem fst_one : fst (1 : Val H) = 1 := rfl

@[simp] theorem snd_one : snd (1 : Val H) = 1 := rfl

@[simp] theorem pair_one : pair (1 : Val H) 1 = 1 := by
  funext f; simp only [pair]; cases f 0 <;> rfl

theorem pair_mul (x y x' y' : Val H) : pair (x * x') (y * y') = pair x y * pair x' y' := by
  funext f; simp only [pair, Pi.mul_apply]; cases f 0 <;> rfl

@[simp] theorem fst_smul (x : Val H) (y : Val K) : fst (x • y) = fst x • fst y := rfl

@[simp] theorem snd_smul (x : Val H) (y : Val K) : snd (x • y) = snd x • snd y := rfl

theorem pair_smul (x y : Val H) (x' y' : Val K) :
    pair (x • x') (y • y') = pair x y • pair x' y' := by
  funext f; simp only [pair, Pi.smul_apply']; cases f 0 <;> rfl

/-- Environments of points or of arrows. -/
abbrev Pts (H : Type u) : Type u := Nat → Val H

theorem cons_mul (x y : Val H) (φ ψ : Pts H) :
    cons (x * y) (φ * ψ) = cons x φ * cons y ψ := by
  funext i; cases i <;> rfl

@[simp] theorem cons_one : cons (1 : Val H) (1 : Pts H) = 1 := by
  funext i; cases i <;> rfl

/-- Move the values of an environment. -/
def act (φ : Pts H) (e : Env K) : Env K := (e.1, fun i => φ i • e.2 i)

@[simp] theorem act_one (e : Env K) : act (1 : Pts H) e = e :=
  Prod.ext rfl (funext fun i => one_smul _ (e.2 i))

@[simp] theorem act_zero (φ : Pts H) : act φ (0 : Env K) = 0 :=
  Prod.ext rfl (funext fun i => smul_zero (φ i))

theorem act_push (α : Val H) (φ : Pts H) (x : Val K) (e : Env K) :
    act (cons α φ) (push x e) = push (α • x) (act φ e) :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

/-! ## Denotations -/

/-- The denotation of a type. -/
structure TyDen (H K : Type u) [Group H] [AddCommGroup K] where
  /-- The end of the arrow `α` over `φ` from the point `a`. -/
  tgt : Pts H → Val H → Val H → Val H
  /-- The multiplier of the arrow `α` over `φ`. -/
  m : Pts H → Val H → Val H
  /-- The arrows. -/
  ar : Val H → Prop
  /-- The points. -/
  ob : Pts H → Val H → Prop
  /-- The differential at a point. -/
  D : Pts H → Val H → (Env K × Val K →+ Val K)

/-- The denotation of a term. -/
structure TmDen (H K : Type u) [Group H] [AddCommGroup K] where
  /-- The point. -/
  ob : Pts H → Val H
  /-- The arrow over an arrow of the environment. -/
  ar : Pts H →* Val H
  /-- The value. -/
  ch : Pts H → (Env K →+ Val K)

/-- Denotations. -/
abbrev Den (H K : Type u) [Group H] [AddCommGroup K] : Kind → Type u
  | .ty => TyDen H K
  | .tm => TmDen H K

variable (G H K) in
/-- The data of the model: holonomies of the edges, a differential on the coefficients, and weights
of edges and relations. -/
structure Data where
  /-- The holonomy of an edge. -/
  hol : ∀ {v w : G.Vertex}, G.Edge v w → H
  /-- The differential of the coefficients. -/
  d : K →+ K
  /-- The weight of an edge. -/
  edge : ∀ {v w : G.Vertex}, G.Edge v w → K
  /-- The weight of a relation. -/
  rel : ∀ {v w : G.Vertex}, BasePath G v w → BasePath G v w → K
  /-- The holonomies respect the differential. -/
  d_smul : ∀ (h : H) (k : K), d (h • k) = h • d k
  d_d : ∀ k, d (d k) = 0
  d_edge : ∀ {v w : G.Vertex} (e : G.Edge v w), d (edge e) = 0

/-- A constant value. -/
def const (k : K) : Env K →+ Val K where
  toFun e _ := e.1 • k
  map_zero' := funext fun _ => zero_zsmul _
  map_add' _ _ := funext fun _ => add_zsmul _ _ _

/-- The unit: a term with trivial point, arrow and value. -/
def unit : TmDen H K := ⟨fun _ => 1, 1, fun _ => 0⟩

/-- The value of the variable `i`. -/
def proj (i : Nat) : Env K →+ Val K where
  toFun e := e.2 i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Scaling by `h`. -/
def scale (h : Val H) : Val K →+ Val K := DistribSMul.toAddMonoidHom _ h

@[simp] theorem scale_apply (h : Val H) (x : Val K) : scale h x = h • x := rfl

/-- The base point of a motive for path induction. -/
abbrev start (a : Val H) (γ : Pts H) : Pts H := cons 1 (cons a γ)

/-- The arrow of a motive for path induction that goes along a path. -/
abbrev along (p : Val H) : Pts H := cons 1 (cons p 1)

/-- The value of a path in the environment of a motive. -/
abbrev edgeEnv (x : Val K) : Env K := push 0 (push x 0)

theorem edgeEnv_add (x y : Val K) : edgeEnv (x + y) = edgeEnv x + edgeEnv y := by
  rw [← Chain.push_add, ← Chain.push_add, add_zero, add_zero]

/-- The denotation of the base type, and of families. -/
def base (d : K →+ K) : TyDen H K where
  tgt _ _ a := a
  m _ α := α
  ar _ := True
  ob _ _ := True
  D _ _ :=
    { toFun := fun x f => d (x.2 f)
      map_zero' := funext fun _ => map_zero d
      map_add' := fun _ _ => funext fun _ => map_add d _ _ }

variable (W : Data G H K)

/-- The denotation of a raw expression. -/
def eval : {k : Kind} → Exp S k → Den H K k
  | _, .sig A B =>
      { tgt := fun φ α a => pair ((eval A).tgt φ (fst α) (fst a))
          ((eval B).tgt (cons (fst α) φ) (snd α) (snd a))
        m := fun φ α => pair ((eval A).m φ (fst α)) ((eval B).m (cons (fst α) φ) (snd α))
        ar := fun α => (eval A).ar (fst α) ∧ (eval B).ar (snd α)
        ob := fun γ a => (eval A).ob γ (fst a) ∧ (eval B).ob (cons (fst a) γ) (snd a)
        D := fun γ a =>
          { toFun := fun x => pair ((eval A).D γ (fst a) (x.1, fst x.2))
              ((eval B).D (cons (fst a) γ) (snd a) (push (fst x.2) x.1, snd x.2))
            map_zero' := by simp [← Prod.zero_eq_mk]
            map_add' := fun x y => by
              rw [← Chain.pair_add, ← map_add, ← map_add]
              exact congrArg₂ pair rfl
                (congrArg ((eval B).D _ _) (Prod.ext (Chain.push_add _ _ _ _) rfl)) } }
  | _, .id A a b =>
      { tgt := fun φ _ q => ((eval a).ar φ)⁻¹ * q * (eval b).ar φ
        m := fun φ _ => (eval A).m φ ((eval a).ar φ)
        ar := fun α => α = 1
        ob := fun γ q => (eval A).ar q ∧ (eval A).tgt 1 q ((eval a).ob γ) = (eval b).ob γ
        D := fun γ q =>
          { toFun := fun x => (eval A).m 1 q • (eval b).ch γ x.1 - (eval a).ch γ x.1 -
              (eval A).D γ ((eval a).ob γ) (0, x.2)
            map_zero' := by simp [← Prod.zero_eq_mk]
            map_add' := fun x y => by
              have : (eval A).D γ ((eval a).ob γ) (0, x.2 + y.2) =
                  (eval A).D γ ((eval a).ob γ) (0, x.2) +
                    (eval A).D γ ((eval a).ob γ) (0, y.2) := by
                rw [← map_add, Prod.mk_add_mk, add_zero]
              simp only [Prod.fst_add, Prod.snd_add, map_add, this, smul_add]
              abel } }
  | .ty, _ => base W.d
  | _, .var i => ⟨fun γ => γ i, ⟨⟨fun φ => φ i, rfl⟩, fun _ _ => rfl⟩, fun _ => proj i⟩
  | _, .edge e => ⟨fun _ _ => W.hol e, 1, fun _ => const (W.edge e)⟩
  | _, .rel p q => ⟨fun _ => 1, 1, fun _ => const (W.rel p q)⟩
  | _, .pair _ a b =>
      { ob := fun γ => pair ((eval a).ob γ) ((eval b).ob γ)
        ar :=
          { toFun := fun φ => pair ((eval a).ar φ) ((eval b).ar φ)
            map_one' := by simp
            map_mul' := fun φ ψ => by simp only [map_mul, pair_mul] }
        ch := fun γ =>
          { toFun := fun e => pair ((eval a).ch γ e) ((eval b).ch γ e)
            map_zero' := by simp
            map_add' := fun x y => by simp only [map_add, Chain.pair_add] } }
  | _, .fst s =>
      { ob := fun γ => fst ((eval s).ob γ)
        ar := { toFun := fun φ => fst ((eval s).ar φ), map_one' := by simp, map_mul' := by simp }
        ch := fun γ =>
          { toFun := fun e => fst ((eval s).ch γ e), map_zero' := by simp, map_add' := by simp } }
  | _, .snd s =>
      { ob := fun γ => snd ((eval s).ob γ)
        ar := { toFun := fun φ => snd ((eval s).ar φ), map_one' := by simp, map_mul' := by simp }
        ch := fun γ =>
          { toFun := fun e => snd ((eval s).ch γ e), map_zero' := by simp, map_add' := by simp } }
  | _, .J C a d _ p =>
      { ob := fun γ => (eval C).tgt (along ((eval p).ob γ)) 1 ((eval d).ob γ)
        ar := (eval d).ar
        ch := fun γ =>
          { toFun := fun e => ((eval C).m (along ((eval p).ob γ)) 1)⁻¹ • ((eval d).ch γ e +
              (eval C).D (start ((eval a).ob γ) γ) ((eval d).ob γ)
                (edgeEnv ((eval p).ch γ e), 0))
            map_zero' := by
              rw [map_zero, map_zero, edgeEnv, Chain.push_zero, Chain.push_zero,
                ← Prod.zero_eq_mk, map_zero, add_zero, smul_zero]
            map_add' := fun x y => by
              have : (eval C).D (start ((eval a).ob γ) γ) ((eval d).ob γ)
                  (edgeEnv ((eval p).ch γ (x + y)), 0) = _ :=
                (congrArg ((eval C).D _ _) (Prod.ext ((congrArg edgeEnv
                  (map_add ((eval p).ch γ) x y)).trans (edgeEnv_add _ _))
                    (add_zero _).symm)).trans (map_add _ (_, 0) (_, 0))
              rw [map_add, this, ← smul_add]
              congr 1
              abel } }
  | .tm, _ => unit

/-! ## Laws that hold for raw expressions -/

/-- The arrows of a type, over the arrows of the environment, act on its points and values. -/
structure Lawful (A : TyDen H K) : Prop where
  tgt_one : ∀ a, A.tgt 1 1 a = a
  tgt_mul : ∀ φ ψ α β a, A.tgt (φ * ψ) (α * β) a = A.tgt ψ β (A.tgt φ α a)
  m_one : A.m 1 1 = 1
  m_mul : ∀ φ ψ α β, A.m (φ * ψ) (α * β) = A.m φ α * A.m ψ β
  ar_one : A.ar 1
  ar_mul : ∀ {α β}, A.ar α → A.ar β → A.ar (α * β)
  ar_inv : ∀ {α}, A.ar α → A.ar α⁻¹

omit [DistribMulAction H K] in
theorem lawful_base (d : K →+ K) : Lawful (base (H := H) d) :=
  ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, trivial, fun _ _ => trivial,
    fun _ => trivial⟩

private def LawfulK : {k : Kind} → Exp S k → Prop
  | .ty, A => Lawful (H := H) (K := K) (eval W A)
  | .tm, _ => True

private theorem lawfulK {k : Kind} (t : Exp S k) : LawfulK W t := by
  induction t with
  | sig A B iA iB =>
      have iA : Lawful (eval W A) := iA
      have iB : Lawful (eval W B) := iB
      refine ⟨fun a => ?_, fun φ ψ α β a => ?_, ?_, fun φ ψ α β => ?_, ⟨iA.ar_one, iB.ar_one⟩,
        fun h h' => ⟨iA.ar_mul h.1 h'.1, iB.ar_mul h.2 h'.2⟩,
        fun h => ⟨iA.ar_inv h.1, iB.ar_inv h.2⟩⟩
      · change pair ((eval W A).tgt 1 1 (fst a)) ((eval W B).tgt (cons 1 1) 1 (snd a)) = a
        rw [cons_one, iA.tgt_one, iB.tgt_one, Chain.pair_eta]
      · change pair ((eval W A).tgt (φ * ψ) (fst α * fst β) (fst a))
          ((eval W B).tgt (cons (fst α * fst β) (φ * ψ)) (snd α * snd β) (snd a)) = _
        rw [cons_mul, iA.tgt_mul, iB.tgt_mul]; rfl
      · change pair ((eval W A).m 1 1) ((eval W B).m (cons 1 1) 1) = 1
        rw [cons_one, iA.m_one, iB.m_one, pair_one]
      · change pair ((eval W A).m (φ * ψ) (fst α * fst β))
          ((eval W B).m (cons (fst α * fst β) (φ * ψ)) (snd α * snd β)) = _
        rw [cons_mul, iA.m_mul, iB.m_mul, pair_mul]; rfl
  | id A a b iA _ _ =>
      have iA : Lawful (eval W A) := iA
      refine ⟨fun q => ?_, fun φ ψ α β q => ?_, ?_, fun φ ψ α β => ?_, rfl, ?_, ?_⟩
      · change ((eval W a).ar 1)⁻¹ * q * (eval W b).ar 1 = q
        rw [map_one, map_one, inv_one, one_mul, mul_one]
      · change ((eval W a).ar (φ * ψ))⁻¹ * q * (eval W b).ar (φ * ψ) =
          ((eval W a).ar ψ)⁻¹ * (((eval W a).ar φ)⁻¹ * q * (eval W b).ar φ) * (eval W b).ar ψ
        simp only [map_mul, mul_inv_rev, mul_assoc]
      · change (eval W A).m 1 ((eval W a).ar 1) = 1
        rw [map_one, iA.m_one]
      · change (eval W A).m (φ * ψ) ((eval W a).ar (φ * ψ)) = _
        rw [map_mul, iA.m_mul]; rfl
      · rintro _ _ rfl rfl; exact one_mul _
      · rintro _ rfl; exact inv_one
  | base => exact lawful_base _
  | fam => exact lawful_base _
  | pi => exact lawful_base _
  | univ => exact lawful_base _
  | el => exact lawful_base _
  | nat => exact lawful_base _
  | _ => trivial

theorem lawful (A : Ty S) : Lawful (eval W A) := lawfulK W A

/-! ## Substitution -/

/-- A change of the environment. -/
structure Change (H K : Type u) [Group H] [AddCommGroup K] where
  /-- What it does to points. -/
  o : Pts H → Pts H
  /-- What it does to arrows. -/
  r : Pts H → Pts H
  /-- What it does to values. -/
  c : Pts H → Env K → Env K
  r_one : r 1 = 1
  c_zero : ∀ γ, c γ 0 = 0

/-- The part of an environment without the newest variable. -/
abbrev tail (γ : Pts H) : Pts H := fun i => γ (i + 1)

/-- A change of the environment under a binder. -/
def Change.lift (E : Change H K) : Change H K where
  o γ := cons (γ 0) (E.o (tail γ))
  r φ := cons (φ 0) (E.r (tail φ))
  c γ e := push (e.2 0) (E.c (tail γ) (pop e))
  r_one := by
    change cons 1 (E.r 1) = 1
    rw [E.r_one, cons_one]
  c_zero γ := by
    change push 0 (E.c (tail γ) 0) = 0
    rw [E.c_zero, Chain.push_zero]

omit [DistribMulAction H K] in
theorem Change.ext {E F : Change H K} (h₁ : E.o = F.o) (h₂ : E.r = F.r) (h₃ : E.c = F.c) :
    E = F := by
  cases E; cases F; cases h₁; cases h₂; cases h₃; rfl

/-- `B` is the denotation `A` in a changed environment. -/
structure TyPull (E : Change H K) (A B : TyDen H K) : Prop where
  tgt : ∀ φ α a, B.tgt φ α a = A.tgt (E.r φ) α a
  m : ∀ φ α, B.m φ α = A.m (E.r φ) α
  ar : ∀ α, B.ar α ↔ A.ar α
  ob : ∀ γ a, B.ob γ a ↔ A.ob (E.o γ) a
  D : ∀ γ a e x, B.D γ a (e, x) = A.D (E.o γ) a (E.c γ e, x)

/-- `t` is the denotation `s` in a changed environment. -/
structure TmPull (E : Change H K) (s t : TmDen H K) : Prop where
  ob : ∀ γ, t.ob γ = s.ob (E.o γ)
  ar : ∀ φ, t.ar φ = s.ar (E.r φ)
  ch : ∀ γ e, t.ch γ e = s.ch (E.o γ) (E.c γ e)

/-- The same for both kinds. -/
def Pull (E : Change H K) : {k : Kind} → Den H K k → Den H K k → Prop
  | .ty, A, B => TyPull E A B
  | .tm, s, t => TmPull E s t

section Pull

variable {E : Change H K} {A B A' B' : Ty S} {a b d p s a' b' d' p' s' : Tm S}

omit [DistribMulAction H K] in
private theorem pull_base (d : K →+ K) : TyPull E (base d) (base d) :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => .rfl, fun _ _ => .rfl, fun _ _ _ _ => rfl⟩

private theorem pull_sig (hA : TyPull E (eval W A) (eval W A'))
    (hB : TyPull E.lift (eval W B) (eval W B')) :
    TyPull E (eval W (.sig A B)) (eval W (.sig A' B')) :=
  ⟨fun _ _ _ => congrArg₂ pair (hA.tgt _ _ _) (hB.tgt _ _ _),
    fun _ _ => congrArg₂ pair (hA.m _ _) (hB.m _ _),
    fun _ => and_congr (hA.ar _) (hB.ar _), fun _ _ => and_congr (hA.ob _ _) (hB.ob _ _),
    fun _ _ _ _ => congrArg₂ pair (hA.D _ _ _ _) (hB.D _ _ _ _)⟩

private theorem pull_id (hA : TyPull E (eval W A) (eval W A'))
    (ha : TmPull E (eval W a) (eval W a')) (hb : TmPull E (eval W b) (eval W b')) :
    TyPull E (eval W (.id A a b)) (eval W (.id A' a' b')) := by
  refine ⟨fun φ _ q => ?_, fun φ _ => ?_, fun _ => .rfl, fun γ q => ?_, fun γ q e x => ?_⟩
  · change ((eval W a').ar φ)⁻¹ * q * (eval W b').ar φ = _
    rw [ha.ar, hb.ar]; rfl
  · change (eval W A').m φ ((eval W a').ar φ) = _
    rw [hA.m, ha.ar]; rfl
  · change (eval W A').ar q ∧ (eval W A').tgt 1 q ((eval W a').ob γ) = (eval W b').ob γ ↔ _
    rw [hA.ar, hA.tgt, ha.ob, hb.ob, E.r_one]; rfl
  · change (eval W A').m 1 q • (eval W b').ch γ e - (eval W a').ch γ e -
      (eval W A').D γ ((eval W a').ob γ) (0, x) = _
    rw [hA.m, hb.ch, ha.ch, ha.ob, hA.D, E.r_one, E.c_zero]; rfl

private theorem pull_pair (ha : TmPull E (eval W a) (eval W a'))
    (hb : TmPull E (eval W b) (eval W b')) :
    TmPull E (eval W (.pair B a b)) (eval W (.pair B' a' b')) :=
  ⟨fun _ => congrArg₂ pair (ha.ob _) (hb.ob _), fun _ => congrArg₂ pair (ha.ar _) (hb.ar _),
    fun _ _ => congrArg₂ pair (ha.ch _ _) (hb.ch _ _)⟩

private theorem pull_fst (hs : TmPull E (eval W s) (eval W s')) :
    TmPull E (eval W (.fst s)) (eval W (.fst s')) :=
  ⟨fun _ => congrArg fst (hs.ob _), fun _ => congrArg fst (hs.ar _),
    fun _ _ => congrArg fst (hs.ch _ _)⟩

private theorem pull_snd (hs : TmPull E (eval W s) (eval W s')) :
    TmPull E (eval W (.snd s)) (eval W (.snd s')) :=
  ⟨fun _ => congrArg snd (hs.ob _), fun _ => congrArg snd (hs.ar _),
    fun _ _ => congrArg snd (hs.ch _ _)⟩

private theorem pull_J {C C' : Ty S} (hC : TyPull E.lift.lift (eval W C) (eval W C'))
    (ha : TmPull E (eval W a) (eval W a')) (hd : TmPull E (eval W d) (eval W d'))
    (hp : TmPull E (eval W p) (eval W p')) :
    TmPull E (eval W (.J C a d b p)) (eval W (.J C' a' d' b' p')) := by
  have r (q : Val H) : E.lift.lift.r (along q) = along q := by
    change cons 1 (cons q (E.r 1)) = _
    rw [E.r_one]
  have c (γ) (x : Val K) : E.lift.lift.c γ (edgeEnv x) = edgeEnv x := by
    change push 0 (push x (E.c _ 0)) = _
    rw [E.c_zero]
  refine ⟨fun γ => ?_, hd.ar, fun γ e => ?_⟩
  · change (eval W C').tgt (along ((eval W p').ob γ)) 1 ((eval W d').ob γ) = _
    rw [hC.tgt, hp.ob, hd.ob, r]; rfl
  · change ((eval W C').m (along ((eval W p').ob γ)) 1)⁻¹ • ((eval W d').ch γ e +
      (eval W C').D (start ((eval W a').ob γ) γ) ((eval W d').ob γ)
        (edgeEnv ((eval W p').ch γ e), 0)) = _
    rw [hC.m, hp.ob, hd.ch, hC.D, ha.ob, hd.ob, hp.ch, r, c]; rfl

omit [DistribMulAction H K] in
private theorem pull_unit : TmPull E (unit : TmDen H K) unit :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

end Pull

/-! ### Renaming -/

/-- The change of the environment that a renaming makes. -/
def renChange (H K : Type u) [Group H] [AddCommGroup K] (ρ : Nat → Nat) : Change H K :=
  ⟨fun γ i => γ (ρ i), fun φ i => φ (ρ i), fun _ e => (e.1, fun i => e.2 (ρ i)), rfl, fun _ => rfl⟩

omit [DistribMulAction H K] in
theorem renChange_lift (ρ : Nat → Nat) :
    renChange H K (liftRen ρ) = (renChange H K ρ).lift := by
  refine Change.ext (funext fun γ => funext fun i => ?_) (funext fun γ => funext fun i => ?_)
    (funext fun γ => funext fun e => Prod.ext rfl (funext fun i => ?_))
  all_goals cases i <;> rfl

theorem pull_ren {k : Kind} (t : Exp S k) :
    ∀ ρ, Pull (renChange H K ρ) (eval W t) (eval W (t.ren ρ)) := by
  induction t with
  | sig A B iA iB => exact fun ρ => pull_sig W (iA ρ) (renChange_lift (H := H) (K := K) ρ ▸ iB _)
  | id A a b iA ia ib => exact fun ρ => pull_id W (iA ρ) (ia ρ) (ib ρ)
  | pair B a b _ ia ib => exact fun ρ => pull_pair W (ia ρ) (ib ρ)
  | fst s ih => exact fun ρ => pull_fst W (ih ρ)
  | snd s ih => exact fun ρ => pull_snd W (ih ρ)
  | J C a d b p iC ia id _ ip =>
      exact fun ρ => pull_J W (by
        rw [← renChange_lift, ← renChange_lift]; exact iC _) (ia ρ) (id ρ) (ip ρ)
  | base => exact fun _ => pull_base _
  | fam => exact fun _ => pull_base _
  | pi => exact fun _ => pull_base _
  | univ => exact fun _ => pull_base _
  | el => exact fun _ => pull_base _
  | nat => exact fun _ => pull_base _
  | var i => exact fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | edge e => exact fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | rel p q => exact fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | _ => exact fun _ => pull_unit

theorem wk_ty (A : Ty S) : TyPull (renChange H K Nat.succ) (eval W A) (eval W A.wk) :=
  pull_ren W A Nat.succ

theorem wk_tm (t : Tm S) : TmPull (renChange H K Nat.succ) (eval W t) (eval W t.wk) :=
  pull_ren W t Nat.succ

/-! ### Substitution -/

/-- The change of the environment that a substitution makes. -/
def subChange (σ : Nat → Tm S) : Change H K where
  o γ i := (eval W (σ i)).ob γ
  r φ i := (eval W (σ i)).ar φ
  c γ e := (e.1, fun i => (eval W (σ i)).ch γ e)
  r_one := funext fun _ => map_one _
  c_zero _ := Prod.ext rfl (funext fun _ => map_zero _)

theorem subChange_lift (σ : Nat → Tm S) : subChange W (lift σ) = (subChange W σ).lift := by
  refine Change.ext (funext fun γ => funext fun i => ?_) (funext fun γ => funext fun i => ?_)
    (funext fun γ => funext fun e => Prod.ext rfl (funext fun i => ?_))
  · cases i with
    | zero => rfl
    | succ i => exact (wk_tm W (σ i)).ob γ
  · cases i with
    | zero => rfl
    | succ i => exact (wk_tm W (σ i)).ar γ
  · cases i with
    | zero => rfl
    | succ i => exact (wk_tm W (σ i)).ch γ _

theorem pull_subst {k : Kind} (t : Exp S k) :
    ∀ σ, Pull (subChange W σ) (eval W t) (eval W (t.subst σ)) := by
  induction t with
  | sig A B iA iB => exact fun σ => pull_sig W (iA σ) (subChange_lift W σ ▸ iB _)
  | id A a b iA ia ib => exact fun σ => pull_id W (iA σ) (ia σ) (ib σ)
  | pair B a b _ ia ib => exact fun σ => pull_pair W (ia σ) (ib σ)
  | fst s ih => exact fun σ => pull_fst W (ih σ)
  | snd s ih => exact fun σ => pull_snd W (ih σ)
  | J C a d b p iC ia id _ ip =>
      exact fun σ => pull_J W (by
        rw [← subChange_lift, ← subChange_lift]; exact iC _) (ia σ) (id σ) (ip σ)
  | base => exact fun _ => pull_base _
  | fam => exact fun _ => pull_base _
  | pi => exact fun _ => pull_base _
  | univ => exact fun _ => pull_base _
  | el => exact fun _ => pull_base _
  | nat => exact fun _ => pull_base _
  | var i => exact fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | edge e => exact fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | rel p q => exact fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | _ => exact fun _ => pull_unit

theorem sub_ty (A : Ty S) (σ : Nat → Tm S) :
    TyPull (subChange W σ) (eval W A) (eval W (A.subst σ)) := pull_subst W A σ

theorem sub_tm (t : Tm S) (σ : Nat → Tm S) :
    TmPull (subChange W σ) (eval W t) (eval W (t.subst σ)) := pull_subst W t σ

end Coef

end ComputationalPaths.DependentPath
