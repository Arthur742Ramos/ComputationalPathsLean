/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.InterpretationTyping
import ComputationalPaths.Path.TypeTheory.DependentPath.UniqueTypes

/-!
# The variables of a context as generators

A context may assume points of the base, paths between them, and points of families over them.
Such a context `Γ` (`Generated Γ`) is itself a presentation: add a vertex, an edge or a point of a
family for each variable.  This gives a graph `genGraph Γ`, families `genFamilies Γ` and relations
`genRel R Γ`, which are the old ones.

The terms in the context `Γ` are the closed terms of the calculus over this larger presentation.
`toGen` replaces each variable by its generator, and `fromGen` goes back.

* `Derivable.toGen`, `Derivable.fromGen`: both directions keep the judgements.
* `tr_toGen_fromGen`, `Derivable.tr_fromGen_toGen`: they are inverse to each other.
* `connected_toGen_iff`, `connected_fromGen_iff`: two terms are connected on one side exactly when
  they are connected on the other.

This is the usual theorem on constants, for a calculus where the constants also come with
relations.  `OpenPaths.lean` draws the consequences.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## The larger presentation -/

/-- The points of the base that the context gives: the vertices, and the variables of type
`base`. -/
inductive GenVertex (Γ : Ctx S) : Type u where
  | old (v : G.Vertex)
  | var (i : Nat) (h : Lookup Γ i .base)

/-- The term of a vertex or of a variable. -/
def GenVertex.tm {Γ : Ctx S} : GenVertex Γ → Tm S
  | old v => .vertex v
  | var i _ => .var i

/-- The edges, and the variables for paths between vertices or variables. -/
inductive GenEdge (Γ : Ctx S) : GenVertex Γ → GenVertex Γ → Type u where
  | old {v w : G.Vertex} (e : G.Edge v w) : GenEdge Γ (.old v) (.old w)
  | var {a b : GenVertex Γ} (i : Nat) (h : Lookup Γ i (.id .base a.tm b.tm)) : GenEdge Γ a b

/-- The given points of a family, and the variables for points of the family. -/
inductive GenPoint (Γ : Ctx S) (F : S.Sym) : GenVertex Γ → Type u where
  | old {v : G.Vertex} (x : S.Pt F v) : GenPoint Γ F (.old v)
  | var {a : GenVertex Γ} (i : Nat) (h : Lookup Γ i (.fam F a.tm)) : GenPoint Γ F a

/-- The graph with the variables of the context as new vertices and edges. -/
abbrev genGraph (Γ : Ctx S) : Graph.{u} := ⟨GenVertex Γ, GenEdge Γ⟩

/-- An edge carries one point to another if it did so before the variables were added. -/
inductive GenOver (Γ : Ctx S) : {F : S.Sym} → {a b : GenVertex Γ} → GenEdge Γ a b →
    GenPoint Γ F a → GenPoint Γ F b → Prop where
  | old {F : S.Sym} {v w : G.Vertex} {e : G.Edge v w} {x : S.Pt F v} {y : S.Pt F w}
      (o : S.Over e x y) : GenOver Γ (.old e) (.old x) (.old y)

/-- The families with the variables of the context as new points.  The optional rules are the
same. -/
def genFamilies (Γ : Ctx S) : Families.{u} (genGraph Γ) where
  Sym := S.Sym
  Pt := GenPoint Γ
  Over := GenOver Γ
  Triangle := S.Triangle
  TriangleAll := S.TriangleAll
  Functions := S.Functions
  ExtBeta := S.ExtBeta
  Universe := S.Universe
  CodeTriangle := S.CodeTriangle
  Sets := S.Sets
  Numbers := S.Numbers
  ExtRefl := S.ExtRefl
  ExtEta := S.ExtEta
  ExtTriangle := S.ExtTriangle
  ExtReflTriangle := S.ExtReflTriangle
  Split := S.Split

/-- A base path in the larger graph. -/
def oldPath (Γ : Ctx S) : {v w : G.Vertex} → BasePath G v w →
    BasePath (genGraph Γ) (.old v) (.old w)
  | _, _, .edge e => .edge (.old e)
  | _, _, .refl v => .refl (G := genGraph Γ) (.old v)
  | _, _, .symm p => .symm (oldPath Γ p)
  | _, _, .trans p q => .trans (oldPath Γ p) (oldPath Γ q)

/-- The old relations, in the larger graph. -/
inductive GenRel (R : Relations G) (Γ : Ctx S) : {a b : GenVertex Γ} →
    BasePath (genGraph Γ) a b → BasePath (genGraph Γ) a b → Prop where
  | old {v w : G.Vertex} {p q : BasePath G v w} (r : R v w p q) :
      GenRel R Γ (oldPath Γ p) (oldPath Γ q)

/-- The old relations, as relations on the larger graph. -/
abbrev genRel (R : Relations G) (Γ : Ctx S) : Relations (genGraph Γ) := fun _ _ => GenRel R Γ

/-- The types of the points of the base, of the paths between two points that are vertices or
variables, and of the points of a family over a vertex or a variable. -/
def IsGen (Γ : Ctx S) (A : Ty S) : Prop :=
  A = .base ∨ (∃ a b : GenVertex Γ, A = .id .base a.tm b.tm) ∨
    ∃ (F : S.Sym) (a : GenVertex Γ), A = .fam F a.tm

/-- **A context of generators.**  Each variable is a point of the base, a path between two points
that are vertices or variables, or a point of a family over a vertex or a variable. -/
def Generated (Γ : Ctx S) : Prop := ∀ i A, Lookup Γ i A → IsGen Γ A

/-- The empty context is a context of generators. -/
theorem Generated.nil : Generated ([] : Ctx S) := fun _ _ l => nomatch l

/-- A vertex or a variable, in a context with one more variable. -/
def GenVertex.wk {Γ : Ctx S} (B : Ty S) : GenVertex Γ → GenVertex (B :: Γ)
  | .old v => .old v
  | .var i h => .var (i + 1) h.succ

theorem GenVertex.tm_wk {Γ : Ctx S} (B : Ty S) : ∀ a : GenVertex Γ, (a.wk B).tm = Exp.wk a.tm
  | .old _ => rfl
  | .var _ _ => rfl

theorem IsGen.wk {Γ : Ctx S} {A : Ty S} (h : IsGen Γ A) (B : Ty S) : IsGen (B :: Γ) A.wk := by
  rcases h with rfl | ⟨a, b, rfl⟩ | ⟨F, a, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨a.wk B, b.wk B, by rw [a.tm_wk, b.tm_wk]; rfl⟩)
  · exact .inr (.inr ⟨F, a.wk B, by rw [a.tm_wk]; rfl⟩)

/-- Add a variable of one of these types. -/
theorem Generated.cons {Γ : Ctx S} (h : Generated Γ) {A : Ty S} (hA : IsGen Γ A) :
    Generated (A :: Γ) := by
  intro i B l
  cases l with
  | zero => exact hA.wk _
  | succ l => exact (h _ _ l).wk _

/-! ## From variables to generators -/

theorem GenVertex.tm_injective {Γ : Ctx S} : Function.Injective (GenVertex.tm (Γ := Γ)) := by
  rintro (v | ⟨i, h⟩) (w | ⟨j, h'⟩) e <;> cases e <;> rfl

/-- The old constants, in the larger presentation. -/
def toGen (Γ : Ctx S) : Interp S (genFamilies Γ) where
  sym := id
  vertex v := .vertex (G := genGraph Γ) (.old v)
  point x := .point (S := genFamilies Γ) (GenPoint.old x)
  edge e := .edge (G := genGraph Γ) (.old e)
  rel p q := .rel (oldPath Γ p) (oldPath Γ q)
  over e x y := .over (S := genFamilies Γ) (GenEdge.old e) (GenPoint.old x) (GenPoint.old y)

open Classical in
/-- The generator for a variable of the context. -/
noncomputable def genVar (Γ : Ctx S) (i : Nat) : Tm (genFamilies Γ) :=
  if h : Lookup Γ i .base then .vertex (G := genGraph Γ) (.var i h)
  else if h : ∃ a b : GenVertex Γ, Lookup Γ i (.id .base a.tm b.tm) then
    .edge (G := genGraph Γ) (.var i h.choose_spec.choose_spec)
  else if h : ∃ (F : S.Sym) (a : GenVertex Γ), Lookup Γ i (.fam F a.tm) then
    .point (S := genFamilies Γ) (GenPoint.var i h.choose_spec.choose_spec)
  else .var i

theorem genVar_base {Γ : Ctx S} {i : Nat} (h : Lookup Γ i .base) :
    genVar Γ i = .vertex (G := genGraph Γ) (.var i h) := dif_pos h

theorem genVar_edge {Γ : Ctx S} {i : Nat} {a b : GenVertex Γ}
    (h : Lookup Γ i (.id .base a.tm b.tm)) :
    genVar Γ i = .edge (G := genGraph Γ) (.var i h) := by
  have h₀ : ¬ Lookup Γ i .base := fun k => nomatch k.unique h
  have h₁ : ∃ a b : GenVertex Γ, Lookup Γ i (.id .base a.tm b.tm) := ⟨a, b, h⟩
  rw [genVar, dif_neg h₀, dif_pos h₁]
  have e := h₁.choose_spec.choose_spec.unique h
  have ea : h₁.choose = a := GenVertex.tm_injective (Exp.id.inj e).2.1
  have eb : h₁.choose_spec.choose = b := GenVertex.tm_injective (Exp.id.inj e).2.2
  have key : ∀ {a' b' : GenVertex Γ} (l : Lookup Γ i (.id .base a'.tm b'.tm)), a' = a → b' = b →
      Exp.edge (S := genFamilies Γ) (GenEdge.var i l) = .edge (GenEdge.var i h) := by
    rintro _ _ l rfl rfl; rfl
  exact key _ ea eb

theorem genVar_point {Γ : Ctx S} {i : Nat} {F : S.Sym} {a : GenVertex Γ}
    (h : Lookup Γ i (.fam F a.tm)) :
    genVar Γ i = .point (S := genFamilies Γ) (GenPoint.var i h) := by
  have h₀ : ¬ Lookup Γ i .base := fun k => nomatch k.unique h
  have h₀' : ¬ ∃ a b : GenVertex Γ, Lookup Γ i (.id .base a.tm b.tm) :=
    fun ⟨_, _, k⟩ => nomatch k.unique h
  have h₁ : ∃ (F : S.Sym) (a : GenVertex Γ), Lookup Γ i (.fam F a.tm) := ⟨F, a, h⟩
  rw [genVar, dif_neg h₀, dif_neg h₀', dif_pos h₁]
  have e := h₁.choose_spec.choose_spec.unique h
  have eF : h₁.choose = F := (Exp.fam.inj e).1
  have ea : h₁.choose_spec.choose = a := GenVertex.tm_injective (Exp.fam.inj e).2
  have key : ∀ {F' : S.Sym} {a' : GenVertex Γ} (l : Lookup Γ i (.fam F' a'.tm)), F' = F → a' = a →
      Exp.point (S := genFamilies Γ) (GenPoint.var i l) = .point (GenPoint.var i h) := by
    rintro _ _ l rfl rfl; rfl
  exact key _ eF ea

@[simp] theorem GenVertex.tr_toGen {Γ : Ctx S} (a : GenVertex Γ) :
    Exp.tr a.tm (toGen Γ) (genVar Γ) = .vertex (G := genGraph Γ) a := by
  cases a with
  | old v => rfl
  | var i h => exact genVar_base h

theorem toGen_path (Γ : Ctx S) {v w : G.Vertex} (p : BasePath G v w) :
    (toGen Γ).path p = quote (genFamilies Γ) (oldPath Γ p) := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => simp only [Interp.path, ih]; rfl
  | trans p q ih ih' => simp only [Interp.path, ih, ih']; rfl

theorem toGen_ok (R : Relations G) (Γ : Ctx S) : (toGen Γ).Ok R (genRel R Γ) [] where
  rules := ⟨id, id, id, id, id, id, id, id, id, id, id, id, id⟩
  vertex v := .vertex (G := genGraph Γ) (.old v) .nil
  point x := .point (S := genFamilies Γ) (GenPoint.old x) .nil
  edge e := .edge (G := genGraph Γ) (.old e) .nil
  rel r := by
    simp only [toGen_path]
    exact .rel .nil (.old r)
  over o := .over (S := genFamilies Γ) .nil (GenOver.old o)

theorem genVar_ok (R : Relations G) {Γ : Ctx S} (hΓ : Generated Γ) :
    TrOk (genRel R Γ) Γ [] (toGen Γ) (genVar Γ) := by
  intro i A l
  rcases hΓ i A l with rfl | ⟨a, b, rfl⟩ | ⟨F, a, rfl⟩
  · rw [genVar_base l]; exact .vertex _ .nil
  · rw [genVar_edge l]; simp only [Exp.tr, GenVertex.tr_toGen]; exact .edge _ .nil
  · rw [genVar_point l]; simp only [Exp.tr, GenVertex.tr_toGen]
    exact .point (S := genFamilies Γ) (GenPoint.var i l) .nil

/-! ## From generators to variables -/

/-- The base path of the old graph that a base path of the larger graph comes from, if it uses no
new generator. -/
noncomputable def cutPath {Γ : Ctx S} : {a b : GenVertex Γ} → BasePath (genGraph Γ) a b →
    Option (Σ v w : G.Vertex, BasePath G v w)
  | _, _, .edge (.old e) => some ⟨_, _, .edge e⟩
  | _, _, .edge (.var _ _) => none
  | _, _, .refl (GenVertex.old v) => some ⟨v, v, .refl v⟩
  | _, _, .refl (GenVertex.var _ _) => none
  | _, _, .symm p => (cutPath p).map fun p => ⟨_, _, p.2.2.symm⟩
  | _, _, .trans p q => open Classical in
      match cutPath p, cutPath q with
      | some ⟨v, w, p⟩, some ⟨w', x, q⟩ => if h : w = w' then some ⟨v, x, p.trans (h ▸ q)⟩ else none
      | _, _ => none

@[simp] theorem cutPath_oldPath (Γ : Ctx S) {v w : G.Vertex} (p : BasePath G v w) :
    cutPath (oldPath Γ p) = some ⟨v, w, p⟩ := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => simp only [oldPath, cutPath, ih, Option.map_some]
  | trans p q ih ih' => simp only [oldPath, cutPath, ih, ih', dite_true]

open Classical in
/-- The path of an old relation, if both sides come from the old graph. -/
noncomputable def cutRel {Γ : Ctx S} {a b : GenVertex Γ} (p q : BasePath (genGraph Γ) a b) : Tm S :=
  match cutPath p, cutPath q with
  | some ⟨v, w, p⟩, some ⟨v', w', q⟩ =>
      if h : v' = v ∧ w' = w then .rel p (h.1 ▸ h.2 ▸ q) else .var 0
  | _, _ => .var 0

@[simp] theorem cutRel_oldPath (Γ : Ctx S) {v w : G.Vertex} (p q : BasePath G v w) :
    cutRel (oldPath Γ p) (oldPath Γ q) = .rel p q := by
  simp only [cutRel, cutPath_oldPath, and_self, dite_true]

open Classical in
/-- The dependent path over an old edge, if the points are old too. -/
noncomputable def cutOver {Γ : Ctx S} {F : S.Sym} {a b : GenVertex Γ} (e : GenEdge Γ a b)
    (x : GenPoint Γ F a) (y : GenPoint Γ F b) : Tm S :=
  if h : ∃ t : Tm S, ∃ (v w : G.Vertex) (e' : G.Edge v w) (x' : S.Pt F v) (y' : S.Pt F w),
      (⟨a, b, e, x, y⟩ : Σ' (a b : GenVertex Γ) (_ : GenEdge Γ a b) (_ : GenPoint Γ F a),
        GenPoint Γ F b) = ⟨_, _, .old e', .old x', .old y'⟩ ∧ t = .over e' x' y' then
    h.choose else .var 0

@[simp] theorem cutOver_old (Γ : Ctx S) {F : S.Sym} {v w : G.Vertex} (e : G.Edge v w)
    (x : S.Pt F v) (y : S.Pt F w) :
    cutOver (Γ := Γ) (.old e) (.old x) (.old y) = .over e x y := by
  have h : ∃ t : Tm S, ∃ (v' w' : G.Vertex) (e' : G.Edge v' w') (x' : S.Pt F v') (y' : S.Pt F w'),
      (⟨.old v, .old w, .old e, .old x, .old y⟩ : Σ' (a b : GenVertex Γ) (_ : GenEdge Γ a b)
        (_ : GenPoint Γ F a), GenPoint Γ F b) = ⟨_, _, .old e', .old x', .old y'⟩ ∧
        t = .over e' x' y' := ⟨_, v, w, e, x, y, rfl, rfl⟩
  rw [cutOver, dif_pos h]
  obtain ⟨v', w', e', x', y', k, ht⟩ := h.choose_spec
  rw [ht]
  cases k
  rfl

/-- The terms of the generators in the context: the constants for the old ones, and the variables
for the new ones. -/
noncomputable def fromGen (Γ : Ctx S) : Interp (genFamilies Γ) S where
  sym := id
  vertex := GenVertex.tm
  point
    | .old x => .point x
    | .var i _ => .var i
  edge
    | .old e => .edge e
    | .var i _ => .var i
  rel := cutRel
  over := cutOver

theorem fromGen_path_oldPath (Γ : Ctx S) {v w : G.Vertex} (p : BasePath G v w) :
    (fromGen Γ).path (oldPath Γ p) = quote S p := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => simp only [oldPath, Interp.path, ih]; rfl
  | trans p q ih ih' => simp only [oldPath, Interp.path, ih, ih']; rfl

theorem fromGen_ok {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) :
    (fromGen Γ).Ok (genRel R Γ) R Γ where
  rules := ⟨id, id, id, id, id, id, id, id, id, id, id, id, id⟩
  vertex
    | .old v => .vertex v hΓ
    | .var _ l => .var hΓ l
  point
    | .old x => .point x hΓ
    | .var _ l => .var hΓ l
  edge
    | .old e => .edge e hΓ
    | .var _ l => .var hΓ l
  rel r := by
    obtain ⟨r⟩ := r
    simp only [fromGen_path_oldPath]
    rw [show (fromGen Γ).rel (oldPath Γ _) (oldPath Γ _) = _ from cutRel_oldPath Γ _ _]
    exact .rel hΓ r
  over := fun {F _ _ _ _ _} o => by
    cases o with
    | @old _ _ e x y o =>
      have := Derivable.over (R := R) hΓ o
      rw [← cutOver_old Γ (F := F) e x y] at this
      exact this

/-! ## There and back -/

/-- **From variables to generators and back is the identity.** -/
theorem tr_toGen_fromGen {k : Kind} (Γ : Ctx S) (t : Exp S k) :
    (t.tr (toGen Γ) (genVar Γ)).tr (fromGen Γ) .var = t := by
  have e : (toGen Γ).comp (fromGen Γ) .var = .self S := by
    simp only [Interp.comp, toGen, Exp.tr, fromGen, cutRel_oldPath, cutOver_old]; rfl
  have e' : (fun i => Exp.tr (genVar Γ i) (fromGen Γ) .var) = .var := by
    funext i
    simp only [genVar]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  rw [Exp.tr_tr, e, e', Exp.tr_self_var]

/-- Two interpretations give the same terms to the constants that occur in derivations. -/
structure Interp.Agree {G' : Graph.{u}} {S' : Families.{u} G'} (R : Relations G)
    (I I' : Interp S S') : Prop where
  sym : I.sym = I'.sym
  vertex : ∀ v, I.vertex v = I'.vertex v
  point : ∀ {F v} (x : S.Pt F v), I.point x = I'.point x
  edge : ∀ {v w} (e : G.Edge v w), I.edge e = I'.edge e
  rel : ∀ {v w} {p q : BasePath G v w}, R v w p q → I.rel p q = I'.rel p q
  over : ∀ {F v w} {e : G.Edge v w} {x : S.Pt F v} {y : S.Pt F w}, S.Over e x y →
    I.over e x y = I'.over e x y

theorem Interp.Agree.wk {G' : Graph.{u}} {S' : Families.{u} G'} {I I' : Interp S S'}
    (h : I.Agree R I') : I.wk.Agree R I'.wk where
  sym := h.sym
  vertex v := congrArg Exp.wk (h.vertex v)
  point x := congrArg Exp.wk (h.point x)
  edge e := congrArg Exp.wk (h.edge e)
  rel r := congrArg Exp.wk (h.rel r)
  over o := congrArg Exp.wk (h.over o)

/-- Two substitutions agree on the variables of a context. -/
def SubAgree {G' : Graph.{u}} {S' : Families.{u} G'} (Γ : Ctx S) (σ σ' : Nat → Tm S') : Prop :=
  ∀ i A, Lookup Γ i A → σ i = σ' i

theorem SubAgree.lift {G' : Graph.{u}} {S' : Families.{u} G'} {Γ : Ctx S} {σ σ' : Nat → Tm S'}
    (h : SubAgree Γ σ σ') (A : Ty S) : SubAgree (A :: Γ) (lift σ) (lift σ') := by
  intro i B l
  cases l with
  | zero => rfl
  | succ l => exact congrArg Exp.wk (h _ _ l)

/-- The translation of a derivable expression depends only on the terms for its variables and for
the constants that occur in derivations. -/
theorem Derivable.tr_congr {G' : Graph.{u}} {S' : Families.{u} G'} {j : Judgement S}
    (h : Derivable R j) : ∀ {I I' : Interp S S'}, I.Agree R I' → ∀ {σ σ' : Nat → Tm S'},
    match j with
    | .ctx _ => True
    | .ty Γ A => SubAgree Γ σ σ' → A.tr I σ = A.tr I' σ'
    | .tm Γ a _ => SubAgree Γ σ σ' → Exp.tr a I σ = Exp.tr a I' σ' := by
  induction h with
  | nil => exact fun _ _ _ => trivial
  | cons => exact fun _ _ _ => trivial
  | rel _ r => exact fun h _ _ _ => h.rel r
  | over _ o => exact fun h _ _ _ => h.over o
  | vertex v => exact fun h _ _ _ => h.vertex v
  | point x => exact fun h _ _ _ => h.point x
  | edge e => exact fun h _ _ _ => h.edge e
  | var _ l => exact fun _ _ _ e => e _ _ l
  | fam F _ ih => exact fun h _ _ e => by simp only [Exp.tr, h.sym, ih h e]
  | _ =>
    intro I I' h σ σ' e
    have h₁ := h.wk
    have h₂ := h₁.wk
    have e₁ := e.lift
    have e₂ := fun A B => (e₁ A).lift B
    simp only [Exp.tr] <;> congr 1 <;> apply_assumption <;>
      first | assumption | exact e₁ _ | exact e₂ _ _

theorem fromGen_comp_toGen (R : Relations G) (Γ : Ctx S) :
    ((fromGen Γ).comp (toGen Γ) (genVar Γ)).Agree (genRel R Γ) (.self _) where
  sym := rfl
  vertex := GenVertex.tr_toGen
  point
    | .old _ => rfl
    | .var _ l => genVar_point l
  edge
    | .old _ => rfl
    | .var _ l => genVar_edge l
  rel := by
    rintro _ _ _ _ ⟨r⟩
    exact congrArg (Exp.tr · (toGen Γ) (genVar Γ)) (cutRel_oldPath Γ _ _)
  over := by
    rintro _ _ _ _ _ _ ⟨o⟩
    exact congrArg (Exp.tr · (toGen Γ) (genVar Γ)) (cutOver_old Γ _ _ _)

/-- **From generators to variables and back is the identity**, on derivable closed terms. -/
theorem Derivable.tr_fromGen_toGen {Γ : Ctx S} {t : Tm (genFamilies Γ)} {A : Ty (genFamilies Γ)}
    (h : Derivable (genRel R Γ) (tm [] t A)) :
    Exp.tr (Exp.tr t (fromGen Γ) .var) (toGen Γ) (genVar Γ) = t := by
  rw [Exp.tr_tr]
  exact (h.tr_congr (fromGen_comp_toGen R Γ) (σ' := .var) (fun _ _ l => nomatch l)).trans
    (Exp.tr_self_var t)

/-- The same for closed types. -/
theorem Derivable.tr_fromGen_toGen_ty {Γ : Ctx S} {A : Ty (genFamilies Γ)}
    (h : Derivable (genRel R Γ) (ty [] A)) :
    (A.tr (fromGen Γ) .var).tr (toGen Γ) (genVar Γ) = A := by
  rw [Exp.tr_tr]
  exact (h.tr_congr (fromGen_comp_toGen R Γ) (σ' := .var) (fun _ _ l => nomatch l)).trans
    (Exp.tr_self_var A)

/-! ## The two directions on judgements -/

/-- **Variables become generators.**  A term in a context of generators is a closed term over the
larger presentation. -/
theorem Derivable.toGen {Γ : Ctx S} (hΓ : Generated Γ) {t : Tm S} {A : Ty S}
    (h : Derivable R (tm Γ t A)) : Derivable (genRel R Γ)
      (tm [] (Exp.tr t (toGen Γ) (genVar Γ)) (A.tr (DependentPath.toGen Γ) (genVar Γ))) :=
  h.trStable _ _ _ .nil (toGen_ok R Γ) (genVar_ok R hΓ)

/-- **Generators become variables.** -/
theorem Derivable.fromGen {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) {t : Tm (genFamilies Γ)}
    {A : Ty (genFamilies Γ)} (h : Derivable (genRel R Γ) (tm [] t A)) :
    Derivable R (tm Γ (Exp.tr t (fromGen Γ) .var) (A.tr (DependentPath.fromGen Γ) .var)) :=
  h.trStable _ _ _ hΓ (fromGen_ok hΓ) fun _ _ l => nomatch l

/-- Two terms in a context of generators are connected exactly when the closed terms over the larger
presentation are. -/
theorem connected_toGen_iff {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) (hg : Generated Γ) {A : Ty S}
    {s t : Tm S} : Connected (genRel R Γ) [] (A.tr (toGen Γ) (genVar Γ))
      (Exp.tr s (toGen Γ) (genVar Γ)) (Exp.tr t (toGen Γ) (genVar Γ)) ↔ Connected R Γ A s t := by
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ⟨_, hu.toGen hg⟩⟩
  have := Derivable.fromGen hΓ hu
  simp only [Exp.tr] at this
  rw [tr_toGen_fromGen, tr_toGen_fromGen, tr_toGen_fromGen] at this
  exact ⟨_, this⟩

/-- Two closed terms over the larger presentation are connected exactly when the terms in the
context are. -/
theorem connected_fromGen_iff {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) (hg : Generated Γ)
    {A : Ty (genFamilies Γ)} {s t : Tm (genFamilies Γ)} (hA : Derivable (genRel R Γ) (ty [] A))
    (hs : Derivable (genRel R Γ) (tm [] s A)) (ht : Derivable (genRel R Γ) (tm [] t A)) :
    Connected R Γ (A.tr (fromGen Γ) .var) (Exp.tr s (fromGen Γ) .var)
      (Exp.tr t (fromGen Γ) .var) ↔ Connected (genRel R Γ) [] A s t := by
  rw [← connected_toGen_iff hΓ hg, hs.tr_fromGen_toGen, ht.tr_fromGen_toGen,
    hA.tr_fromGen_toGen_ty]

end ComputationalPaths.DependentPath
