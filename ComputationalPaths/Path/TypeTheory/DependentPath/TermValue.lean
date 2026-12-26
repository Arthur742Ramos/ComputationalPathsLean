/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.VertexData
import ComputationalPaths.Path.TypeTheory.DependentPath.Depth
import ComputationalPaths.Path.TypeTheory.DependentPath.IdentityFamily
import ComputationalPaths.Path.TypeTheory.DependentPath.PairValue
import ComputationalPaths.Path.TypeTheory.DependentPath.Recursion
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitDepth
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseTerms
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseUaMap
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRulePath

/-!
# The values of all terms

One recursion over the raw syntax gives every term a value, and every type and every term a code, at
every stage `c` and for every assignment of terms, values and codes to the variables.

* `Asg`: an assignment.  `Asg.res` restricts it, `Asg.cons` adds a variable.
* `sem`: the recursion.  `val` is the value of a term and `code` is the code of a type, or of the
  type of a term.  Terms do not name their types, but path induction has to know the type of the
  start of the path, so a term carries this code.
* The values of `refl`, `J`, `pair` and of their computation rules are the ones that satisfy
  `IsRefl`, `IsInduction`, `IsBeta` and `IsPair`.  The value of the eta step is the one for which
  the triangle rule holds (`IsEta`).  A path between paths (`rel`, `triangle`, `fnExtBeta`,
  `fnExtRefl`) has a constant value.
* The value of `lam` at an argument is the value of the body, moved back along the computation rule
  (`lamVal`).  The value of `fnExt` is the one for which the value rule holds (`ExtSpec`),
  along any path of the value rule (`ValueRulePath.lean`).
* The value of `split` is that of the derived elimination rule (`SplitTerms.lean`), moved back along
  the path between the two.  The value of `splitBeta` is that of the computation of the derived
  rule, moved along a path.
* `sem_sig`, `sem_J`, …: the equations of the recursion.

The recursion is on the depth and the size of a term, because the value of the eta step mentions the
two beta steps (`Depth.lean`).  The values of edges are a parameter.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-! ## Assignments -/

/-- Terms, values and codes for all variables. -/
@[ext] structure Asg (c : Stage S) where
  /-- The terms. -/
  tm : Nat → Tm S
  /-- Their values. -/
  val : Nat → Value c
  /-- The codes of their types. -/
  cod : Nat → Code c

namespace Asg

/-- Restriction of assignments. -/
noncomputable def res (e : Asg c) (ρ : Map c' c) : Asg c' where
  tm i := (e.tm i).subst ρ.sub
  val i := (e.val i).res ρ
  cod i := (e.cod i).res ρ

/-- One more variable. -/
def cons (e : Asg c) (t : Tm S) (x : Value c) (T : Code c) : Asg c where
  tm := DependentPath.cons t e.tm
  val := DependentPath.cons x e.val
  cod := DependentPath.cons T e.cod

/-- Rename the variables. -/
def ren (e : Asg c) (r : Nat → Nat) : Asg c := ⟨fun i => e.tm (r i), fun i => e.val (r i),
  fun i => e.cod (r i)⟩

theorem res_id (e : Asg c) : e.res (.id c) = e :=
  Asg.ext (funext fun _ => Exp.subst_var _) (funext fun _ => Value.res_id _)
    (funext fun _ => Code.res_id _)

theorem res_res (e : Asg c) (ρ : Map c' c) (τ : Map c'' c') :
    (e.res ρ).res τ = e.res (ρ.comp τ) :=
  Asg.ext (funext fun _ => Exp.subst_subst _ _ _) (funext fun _ => Value.res_res _ _ _)
    (funext fun _ => Code.res_res _ _ _)

theorem res_cons (e : Asg c) (t : Tm S) (x : Value c) (T : Code c) (ρ : Map c' c) :
    (e.cons t x T).res ρ = (e.res ρ).cons (t.subst ρ.sub) (x.res ρ) (T.res ρ) := by
  refine Asg.ext (funext fun i => ?_) (funext fun i => ?_) (funext fun i => ?_) <;>
    cases i <;> rfl

theorem res_ren (e : Asg c) (r : Nat → Nat) (ρ : Map c' c) : (e.ren r).res ρ = (e.res ρ).ren r :=
  rfl

theorem ren_cons (e : Asg c) (r : Nat → Nat) (t : Tm S) (x : Value c) (T : Code c) :
    (e.cons t x T).ren (liftRen r) = (e.ren r).cons t x T := by
  refine Asg.ext (funext fun i => ?_) (funext fun i => ?_) (funext fun i => ?_) <;>
    cases i <;> rfl

theorem cons_ren_succ (e : Asg c) (t : Tm S) (x : Value c) (T : Code c) :
    (e.cons t x T).ren Nat.succ = e := rfl

end Asg

/-! ## Values given by their properties -/

/-- The link that a value of a path consists of. -/
noncomputable def Value.link : Value c → Value c.sq
  | ⟨.path s, z⟩ => ⟨s, z⟩
  | x => x.res c.pr

theorem Value.link_path (z : Value c.sq) : (Value.path z).link = z := rfl

/-- The code of the first component. -/
def Code.fst : Code c → Code c
  | .sig A _ _ => A
  | _ => .base

/-- The code of the second component, if the first component is `t` with the value `x`. -/
def Code.snd : Code c → Tm S → Value c → Code c
  | .sig _ _ B, t, x => B c (.id c) t x
  | _, _, _ => .base

/-- The code of the values of a function at the argument `t` with the value `x`. -/
def Code.cod : Code c → Tm S → Value c → Code c
  | .pi _ _ B, t, x => B c (.id c) t x
  | _, _, _ => .base

/-- The value of `lam A B b`.  At the argument `a` it is the value `y` of `b[a]`, moved back along
the computation rule. -/
def lamVal (T : Code c) (B : Ty S) (F : SndCode c) (A : Ty S) (b : Tm S)
    (y : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c') : Value c :=
  .fn T.ty.valShape B.valShape fun c' ρ a v w => T.Rt c' ρ a v ∧ ∃ l, IsBack (F c' ρ a v)
    (.app ((Exp.lam A B b).subst ρ.sub) a) (b.subst (cons a ρ.sub))
    (.lamBeta (b.subst (lift ρ.sub)) a) (y c' ρ a v) w l

/-- The function that `lamBeta b a` is about.  It is a part of the type of this term. -/
noncomputable def Tm.lamOf (Δ : World S X.rel) (b a : Tm S) : Tm S :=
  Classical.epsilon fun p => ∃ C, Δ.Has (.lamBeta b a) (.id C (.app p a) (b.subst (inst a)))

/-- The value of `app (lam A B b) a` and the link of the computation rule, if `b[a]` has the value
`y` in a type with the code `T`. -/
noncomputable def betaVals (T : Code c) (b a : Tm S) (y : Value c) : Value c × Value c.sq :=
  Classical.epsilon fun r => IsBack T (.app (Tm.lamOf c.world b a) a) (b.subst (inst a))
    (.lamBeta b a) y r.1 r.2

/-- `z` is the value of a path `q` between functions such that its value at an argument, by path
induction, is the value `w` of `β`, moved back along `τ`. -/
def IsExt (D : Family c) (d : Tm S) (x : Value c) (b q : Tm S) (Q : Code c) (β τ : Tm S)
    (w : Value c) (z : Value c.sq) : Prop :=
  ∃ v l, IsInduction D d x b q z v ∧ IsBack Q (.J D.mot D.pt d b q) β τ w v l

/-- The value of `refl a`. -/
noncomputable def reflVal (T : Code c) (a : Tm S) (x : Value c) : Value c :=
  Value.the fun v => ∃ (h : c.world.Has a T.ty) (Y : Value (c.path h)) (κ : Value c.sq),
    IsRefl h T x Y κ ∧ v = .path κ

/-- The value of `J C a d b q`. -/
noncomputable def jVal (D : Family c) (d : Tm S) (x : Value c) (b q : Tm S) (z : Value c.sq) :
    Value c := Value.the (IsInduction D d x b q z)

/-- The family of the elements of the end of a path in the universe that starts at `a`. -/
def elFamily (a : Tm S) (x : Value c) : Family c :=
  ⟨.univ, .univ, a, x, .el (.var 1), fun _ _ _ _ vy _ => .ofVal vy⟩

/-- `z` is the link of the value of `ua a b f g h h'`: it is right, and the transport of every right
value `v` of an element `t` is the value of `f` at `t`, moved back along `uaBeta`.  The points `a`
and `b` and the function `f` have the values `x`, `y` and `w`. -/
def IsUa (a b f g h h' : Tm S) (x y w : Value c) (z : Value c.sq) : Prop :=
  (Code.id .univ a b x y).Rt c (.id c) (.ua a b f g h h') (.path z) ∧
    ∀ (c' : Stage S) (ρ : Map c' c) (t : Tm S) (v : Value c'), (Code.ofVal x).Rt c' ρ t v →
      ∃ l, IsBack (.ofVal (y.res ρ)) ((Tm.uaMove a.wk b.wk f.wk g.wk h.wk h'.wk (.var 0)).subst
          (cons t ρ.sub)) (.app (f.subst ρ.sub) t)
        ((Exp.uaBeta a.wk b.wk f.wk g.wk h.wk h'.wk (.var 0)).subst (cons t ρ.sub))
        ((w.res ρ).ap t v)
        (jVal ((elFamily a x).res ρ) t v (b.subst ρ.sub) ((Exp.ua a b f g h h').subst ρ.sub)
          (z.res ρ.sq)) l

/-- The value of the transport of `t` along `ua a b f g h h'` and the link of the computation rule,
if `b` has the value `y` and `f t` has the value `w`. -/
noncomputable def uaVals (a b f g h h' t : Tm S) (y w : Value c) : Value c × Value c.sq :=
  Value.theLink fun v l => IsBack (.ofVal y) (Tm.uaMove a b f g h h' t) (.app f t)
    (.uaBeta a b f g h h' t) w v l

/-- The value of `a`, if `b` has the value `y`, and the link that belongs to a path `q` from `a` to
`b`. -/
noncomputable def Value.backLink (T : Code c) (a b q : Tm S) (y : Value c) : Value c × Value c.sq :=
  Value.theLink (IsBack T a b q y)

/-- The value of `jBeta C a d`. -/
noncomputable def jBetaVal (D : Family c) (d : Tm S) (x : Value c) : Value c :=
  Value.the fun v => ∃ ζ, IsBeta D d x ζ ∧ v = .path ζ

/-- The values of the two components of a pair and of their computation rules. -/
structure PairVals (c : Stage S) where
  /-- The first component. -/
  fst : Value c
  /-- The second component. -/
  snd : Value c
  /-- The computation of the first component. -/
  fstLink : Value c.sq
  /-- The computation of the second component. -/
  sndLink : Value c.sq

instance : Nonempty (PairVals c) := ⟨⟨.star, .star, .star, .star⟩⟩

/-- The values that belong to `pair B a b`. -/
noncomputable def pairVals (T : Code c) (B : Ty S) (F : SndCode c) (a b : Tm S) (x y : Value c) :
    PairVals c :=
  Classical.epsilon fun p => IsPair T B F a b x y p.fst p.snd p.fstLink p.sndLink

/-- `z` is the value of the eta step: it is right, and with it the path induction over the eta step
gives the value of the two beta steps, moved back along the triangle. -/
def IsEta (P : Code c) (D : Family c) (d : Tm S) (x : Value c) (s q : Tm S) (y : Value c)
    (Q : Code c) (β τ : Tm S) (w : Value c) (z : Value c.sq) : Prop :=
  (Code.id P D.pt s D.val y).Rt c (.id c) q (.path z) ∧ ∃ v l, IsInduction D d x s q z v ∧
    IsBack Q (.J D.mot D.pt d s q) β τ w v l

/-! ## Values of constants -/

namespace Stage

/-- The empty world with one corner. -/
def one (S : Families.{u} X.graph) : Stage S := ⟨⟨[], .nil⟩, Unit, inferInstance⟩

/-- The map to the empty world.  It needs a vertex, because a substitution also gives terms to
variables that do not occur. -/
def toOne (c : Stage S) (v : X.graph.Vertex) : Map c (one S) :=
  ⟨⟨fun _ => .vertex v, fun _ _ l => nomatch l⟩, fun _ => ()⟩

theorem toOne_comp (c : Stage S) (v : X.graph.Vertex) (ρ : Map c' c) :
    (c.toOne v).comp ρ = c'.toOne v := rfl

end Stage

/-- The same data `x` at all corners. -/
noncomputable def Spots.const {Δ : World S X.rel} {a : PointOf Δ .base} (x : Δ.Spot a) (K : Type) :
    Spots Δ K := ⟨a, fun _ => x, fun _ _ => 𝟙 x, fun _ _ _ => Category.id_comp _⟩

/-- The value of a vertex. -/
noncomputable def vertexVal (S : Families.{u} X.graph) (v : X.graph.Vertex) : Value (Stage.one S) :=
  .dots (.const (Spot.vertex (Stage.one S).world v) _)

/-- Values for all edges, in the empty world. -/
abbrev EdgeVals (S : Families.{u} X.graph) : Type _ :=
  ∀ v w : X.graph.Vertex, X.graph.Edge v w → Value (Stage.one S)

/-! ## The recursion -/

/-- The family of a path induction, if the start `a` of the path has the value `x` and a type with
the code `T`. -/
def jFamily (T : Code c) (a : Tm S) (x : Value c) (C : Ty S)
    (F : ∀ c' : Stage S, Map c' c → Tm S → Tm S → Value c' → Value c' → Code c') : Family c :=
  ⟨T.ty, T, a, x, C, F⟩

/-- An assignment with an end `y` and a path `q` from `a` to it. -/
noncomputable def Asg.path (e : Asg c) (T : Code c) (a : Tm S) (x : Value c) (ρ : Map c' c)
    (y q : Tm S) (vy vq : Value c') : Asg c' :=
  ((e.res ρ).cons y vy (T.res ρ)).cons q vq (.id (T.res ρ) (a.subst ρ.sub) y (x.res ρ) vy)

theorem cons_zeros : cons 0 (fun _ => 0) = fun _ => 0 := by funext i; cases i <;> rfl

theorem lex_le {m n a b : Nat} (h : m ≤ n) (h' : a < b) :
    Prod.Lex (fun a b => a < b) (fun a b => a < b) (m, a) (n, b) := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact .left _ _ h
  · exact .right _ h'

theorem lex_lt {m n a b : Nat} (h : m < n) :
    Prod.Lex (fun a b => a < b) (fun a b => a < b) (m, a) (n, b) := .left _ _ h

theorem depth_etaMot_zeros (A B : Ty S) (s : Tm S) :
    (Tm.mapMot (.sig A B) (Tm.onPair (Tm.pairVars B)) (Tm.eta B s)).depth (fun _ => 0) <
      (Exp.pairEta A B s).depth fun _ => 0 := by
  have h := Tm.depth_etaMot_lt A B s fun _ => 0
  rwa [cons_zeros, cons_zeros] at h

theorem depth_extMot_zeros (A B : Ty S) (f f' h : Tm S) :
    (Tm.mapMot B Tm.argApp f.wk).depth (fun _ => 0) <
      (Exp.fnExt A B f f' h).depth fun _ => 0 := by
  have h := Tm.depth_extMot_lt A B f f' h fun _ => 0
  rwa [cons_zeros, cons_zeros, cons_zeros] at h

theorem depth_splitMid_zeros (A B C : Ty S) (c a b : Tm S) :
    (Tm.splitMid A B C c a b).depth (fun _ => 0) <
      (Exp.splitBeta A B C c a b).depth fun _ => 0 := by
  have h := Tm.depth_splitMid_lt A B C c a b fun _ => 0
  rwa [cons_zeros, cons_zeros] at h

theorem depth_wk_zeros {k : Kind} (t : Exp S k) :
    t.wk.depth (fun _ => 0) = t.depth fun _ => 0 := by rw [Exp.wk, Exp.depth_ren]

/-- `t` comes before `t'` in the recursion: it has a smaller depth, or it is not deeper and has a
smaller size. -/
abbrev Exp.Smaller {k k' : Kind} (t : Exp S k) (t' : Exp S k') : Prop :=
  Prod.Lex (fun a b => a < b) (fun a b => a < b) (t.depth fun _ => 0, sizeOf t)
    (t'.depth fun _ => 0, sizeOf t')

/-- Prove that one term comes before another in the recursion. -/
macro "smaller" : tactic => `(tactic| first
  | with_reducible exact lex_lt (Tm.depth_obsBeta_lt_pairEta _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_obsBeta_lt_triangle _ _ _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_obsEta_lt_triangle _ _ _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_etaStart_lt _ _ _ _)
  | with_reducible exact lex_lt (depth_etaMot_zeros _ _ _)
  | with_reducible exact lex_lt (Tm.depth_valueAt_lt _ _ _ _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_extRefl_lt _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_fnExt_values_lt _ _ _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_extEta_lt _ _ _ _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_extEtaBeta_lt _ _ _ _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_ruleOne_lt _ _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_valueRuleRefl_lt _ _ _ _ _)
  | with_reducible exact lex_lt (depth_extMot_zeros _ _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_splitVal_lt _ _ _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_splitVal_pair_lt _ _ _ _ _ _ _)
  | with_reducible exact lex_lt (Tm.depth_splitCase_lt _ _ _ _ _ _ _)
  | with_reducible exact lex_lt (depth_splitMid_zeros _ _ _ _ _ _)
  | (apply lex_lt; simp only [Exp.depth, cons_zeros, depth_quote, depth_wk_zeros] <;> omega)
  | (apply lex_le
     · simp only [Exp.depth, cons_zeros] <;> omega
     · simp <;> omega))

namespace Values

/-- **The values of all terms and the codes of all types.**  A term has a value and the code of its
type.  A type has a code, and the first component means nothing.  The numbers of the recursion are
the depth and the size of the term.  Terms of the rule for sets get no meaning here. -/
noncomputable def sem (E : EdgeVals S) :
    {k : Kind} → Exp S k → {c : Stage S} → Asg c → Value c × Code c
  | _, .base, _, _ => (.star, .base)
  | _, .fam F a, _, e => (.star, .fam F (a.subst e.tm))
  | _, .sig A B, _, e =>
      let T := (sem E A e).2
      (.star, .sig T (B.subst (lift e.tm)) fun _ ρ t x =>
        (sem E B ((e.res ρ).cons t x (T.res ρ))).2)
  | _, .id A a b, _, e =>
      (.star, .id (sem E A e).2 (a.subst e.tm) (b.subst e.tm) (sem E a e).1 (sem E b e).1)
  | _, .var i, _, e => (e.val i, e.cod i)
  | _, .vertex v, c, _ => ((vertexVal S v).res (c.toOne v), .base)
  | _, .point (F := F) (v := v) _, _, _ => (.star, .fam F (.vertex v))
  | _, .edge (v := v) (w := w) p, c, _ => ((E v w p).res (c.toOne v),
      .id .base (.vertex v) (.vertex w) ((vertexVal S v).res (c.toOne v))
        ((vertexVal S w).res (c.toOne w)))
  | _, .rel p q, c, e =>
      let r := sem E (quote S q) e
      (.path (r.1.res c.pr), .id r.2 (quote S p) (quote S q) (sem E (quote S p) e).1 r.1)
  | _, .over (F := F) (v := v) (w := w) p x y, _, _ => (.path .star, .id (.fam F (.vertex w))
      (Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex w) (.edge p) (.point x)) (.point y)
      .star .star)
  | _, .refl a, _, e =>
      let x := sem E a e
      (reflVal x.2 (a.subst e.tm) x.1, .id x.2 (a.subst e.tm) (a.subst e.tm) x.1 x.1)
  | _, .pair B a b, c, e =>
      let x := sem E a e
      let F : SndCode c := fun _ ρ t y => (sem E B ((e.res ρ).cons t y (x.2.res ρ))).2
      let p := pairVals x.2 (B.subst (lift e.tm)) F (a.subst e.tm) (b.subst e.tm) x.1 (sem E b e).1
      (.pair p.fst p.snd, .sig x.2 (B.subst (lift e.tm)) F)
  | _, .fst s, _, e => ((sem E s e).1.fst, (sem E s e).2.fst)
  | _, .snd s, _, e =>
      ((sem E s e).1.snd, (sem E s e).2.snd (.fst (s.subst e.tm)) (sem E s e).1.fst)
  | _, .J C a d b p, c, e =>
      let x := sem E a e
      let D := jFamily x.2 (a.subst e.tm) x.1 (C.subst (lift (lift e.tm))) fun _ ρ y q vy vq =>
        (sem E C (e.path x.2 (a.subst e.tm) x.1 ρ y q vy vq)).2
      let z := (sem E p e).1
      (jVal D (d.subst e.tm) (sem E d e).1 (b.subst e.tm) (p.subst e.tm) z.link,
        D.fam c (.id c) (b.subst e.tm) (p.subst e.tm) (sem E b e).1 z)
  | _, .fstBeta B a b, c, e =>
      let x := sem E a e
      let F : SndCode c := fun _ ρ t y => (sem E B ((e.res ρ).cons t y (x.2.res ρ))).2
      let B' := B.subst (lift e.tm)
      let p := pairVals x.2 B' F (a.subst e.tm) (b.subst e.tm) x.1 (sem E b e).1
      (.path p.fstLink, .id x.2 (.fst (.pair B' (a.subst e.tm) (b.subst e.tm))) (a.subst e.tm)
        p.fst x.1)
  | _, .sndBeta B a b, c, e =>
      let x := sem E a e
      let y := sem E b e
      let F : SndCode c := fun _ ρ t y => (sem E B ((e.res ρ).cons t y (x.2.res ρ))).2
      let B' := B.subst (lift e.tm)
      let s := Exp.pair B' (a.subst e.tm) (b.subst e.tm)
      let β := Exp.fstBeta B' (a.subst e.tm) (b.subst e.tm)
      let p := pairVals x.2 B' F (a.subst e.tm) (b.subst e.tm) x.1 y.1
      (.path p.sndLink, .id (F c (.id c) (a.subst e.tm) x.1)
        (Tm.transport B' (.fst s) (a.subst e.tm) β (.snd s)) (b.subst e.tm)
        (jVal (sndFamily x.2 B' F (.fst s) p.fst) (.snd s) p.snd (a.subst e.tm) β p.fstLink) y.1)
  | _, .pairEta A B s, _, e =>
      let P := Exp.sig A B
      let h := Tm.pairVars B
      let C := Tm.mapMot P (Tm.onPair h) (Tm.eta B s)
      let u := (Tm.onPair h).subst (inst₂ (Tm.eta B s) (.refl (Tm.eta B s)))
      let x := sem E (Tm.eta B s) e
      let T := (sem E P e).2
      let D := jFamily x.2 ((Tm.eta B s).subst e.tm) x.1 (C.subst (lift (lift e.tm)))
        fun _ ρ y q vy vq => (sem E C (e.path x.2 ((Tm.eta B s).subst e.tm) x.1 ρ y q vy vq)).2
      let β := sem E (Tm.obsBeta P B h s) e
      (.the fun v => ∃ z, v = .path z ∧ IsEta T D ((Exp.refl u).subst e.tm) (sem E (.refl u) e).1
          (s.subst e.tm) ((Exp.pairEta A B s).subst e.tm) (sem E s e).1 β.2
          ((Tm.obsBeta P B h s).subst e.tm) ((Exp.triangle A P B h s).subst e.tm) β.1 z,
        .id T ((Tm.eta B s).subst e.tm) (s.subst e.tm) x.1 (sem E s e).1)
  | _, .jBeta C a d, c, e =>
      let x := sem E a e
      let y := sem E d e
      let a' := a.subst e.tm
      let D := jFamily x.2 a' x.1 (C.subst (lift (lift e.tm))) fun _ ρ y q vy vq =>
        (sem E C (e.path x.2 a' x.1 ρ y q vy vq)).2
      let r := reflVal x.2 a' x.1
      (jBetaVal D (d.subst e.tm) y.1, .id (D.fam c (.id c) a' (.refl a') x.1 r)
        (.J (C.subst (lift (lift e.tm))) a' (d.subst e.tm) a' (.refl a')) (d.subst e.tm)
        (jVal D (d.subst e.tm) y.1 a' (.refl a') r.link) y.1)
  | _, .fnExtRefl A B f, c, e =>
      let q := Exp.fnExt A B f f (Tm.reflFam A B f)
      let r := sem E (.refl f) e
      (.path (r.1.res c.pr), .id r.2 (q.subst e.tm) ((Exp.refl f).subst e.tm) (sem E q e).1 r.1)
  | _, .triangle A P B h s, c, e =>
      let β := sem E (Tm.obsBeta P B h s) e
      (.path (β.1.res c.pr), .id β.2 ((Tm.obsEta A P B h s).subst e.tm)
        ((Tm.obsBeta P B h s).subst e.tm) (sem E (Tm.obsEta A P B h s) e).1 β.1)
  | _, .pi A B, _, e =>
      let T := (sem E A e).2
      (.star, .pi T (B.subst (lift e.tm)) fun _ ρ t x =>
        (sem E B ((e.res ρ).cons t x (T.res ρ))).2)
  | _, .lam A B b, c, e =>
      let T := (sem E A e).2
      let F : SndCode c := fun _ ρ t x => (sem E B ((e.res ρ).cons t x (T.res ρ))).2
      (lamVal T (B.subst (lift e.tm)) F (A.subst e.tm) (b.subst (lift e.tm)) fun _ ρ t x =>
        (sem E b ((e.res ρ).cons t x (T.res ρ))).1, .pi T (B.subst (lift e.tm)) F)
  | _, .app f a, _, e =>
      let x := sem E f e
      let y := sem E a e
      (x.1.ap (a.subst e.tm) y.1, x.2.cod (a.subst e.tm) y.1)
  | _, .lamBeta b a, c, e =>
      let x := sem E a e
      let a' := a.subst e.tm
      let b' := b.subst (lift e.tm)
      let y := sem E b (e.cons a' x.1 x.2)
      let p := betaVals y.2 b' a' y.1
      (.path p.2, .id y.2 (.app (Tm.lamOf c.world b' a') a') (b'.subst (inst a')) p.1 y.1)
  | _, .fnExt A B f f' h, c, e =>
      let q := Exp.fnExt A B f f' h
      let C := Tm.mapMot B Tm.argApp f.wk
      let T := (sem E A e).2
      let P := (sem E (.pi A B) e).2
      let x := (sem E f e).1
      let y := (sem E f' e).1
      (.the fun v => ∃ z, v = .path z ∧
          (Code.id P (f.subst e.tm) (f'.subst e.tm) x y).Rt c (.id c) (q.subst e.tm) (.path z) ∧
          ∀ (c' : Stage S) (ρ : Map c' c) (a : Tm S) (v : Value c'), T.Rt c' ρ a v →
            let e' := (e.res ρ).cons a v (T.res ρ)
            let x' := sem E f.wk e'
            let D := jFamily x'.2 (f.wk.subst e'.tm) x'.1 (C.subst (lift (lift e'.tm)))
              fun _ σ y q vy vq =>
                (sem E C (e'.path x'.2 (f.wk.subst e'.tm) x'.1 σ y q vy vq)).2
            let β := sem E (.app h.wk (.var 0)) e'
            ∃ t, c'.world.ValueRule (A.wk.subst e'.tm) (B.wkUnder.subst (lift e'.tm))
              (f.wk.subst e'.tm) (f'.wk.subst e'.tm) (h.wk.subst e'.tm) (e'.tm 0) t ∧
              IsExt D ((Exp.refl (.app f.wk (.var 0))).subst e'.tm)
                (sem E (.refl (.app f.wk (.var 0))) e').1 (f'.wk.subst e'.tm) (q.wk.subst e'.tm)
                β.2 ((Exp.app h.wk (.var 0)).subst e'.tm) t β.1 (z.res ρ.sq),
        .id P (f.subst e.tm) (f'.subst e.tm) x y)
  | _, .fnExtBeta A B f f' h a, c, e =>
      let β := sem E (.app h a) e
      let t := Tm.valueAt B f f' (.fnExt A B f f' h) a
      (.path (β.1.res c.pr), .id β.2 (t.subst e.tm) ((Exp.app h a).subst e.tm) (sem E t e).1 β.1)
  | _, .fnExtEta A B f f' p, c, e =>
      let q := Exp.fnExt A B f f' (Tm.values A B f f' p)
      let y := sem E p e
      (.path (y.1.res c.pr), .id y.2 (q.subst e.tm) (p.subst e.tm) (sem E q e).1 y.1)
  | _, .fnExtTriangle A B f f' p a, c, e =>
      let β := sem E (Tm.extEtaBeta A B f f' p a) e
      (.path (β.1.res c.pr), .id β.2 ((Tm.extEta A B f f' p a).subst e.tm)
        ((Tm.extEtaBeta A B f f' p a).subst e.tm) (sem E (Tm.extEta A B f f' p a) e).1 β.1)
  | _, .fnExtReflTriangle A B f a, c, e =>
      let β := sem E (Tm.valueRuleRefl A B f a) e
      (.path (β.1.res c.pr), .id β.2 ((Exp.fnExtBeta A B f f (Tm.reflFam A B f) a).subst e.tm)
        ((Tm.valueRuleRefl A B f a).subst e.tm)
          (sem E (.fnExtBeta A B f f (Tm.reflFam A B f) a) e).1 β.1)
  | _, .univ, _, _ => (.star, .univ)
  | _, .el a, _, e => (.star, .ofVal (sem E a e).1)
  | _, .code A, _, e => ((sem E A e).2.pointVal, .univ)
  | _, .pack A a, _, e =>
      let T := (sem E A e).2
      (T.packVal (a.subst e.tm) (sem E a e).1, .ofVal T.pointVal)
  | _, .unpack A x, _, e =>
      let T := (sem E A e).2
      (T.unpackVal (x.subst e.tm) (sem E x e).1, T)
  | _, .unpackPack A a, _, e =>
      let T := (sem E A e).2
      let a' := a.subst e.tm
      let v := (sem E a e).1
      let p := T.packVals a' v
      (.path p.2, .id T (.unpack T.ty (.pack T.ty a')) a' p.1 v)
  | _, .packUnpack A x, c, e =>
      let T := (sem E A e).2
      let x' := x.subst e.tm
      let v := (sem E x e).1
      let y := Exp.unpack T.ty x'
      (.path (v.res c.pr), .id (.ofVal T.pointVal) (.pack T.ty y) x'
        (T.packVal y (T.unpackVal x' v)) v)
  | _, .codeTriangle A x, c, e =>
      let T := (sem E A e).2
      let x' := x.subst e.tm
      let v := T.unpackVal x' (sem E x e).1
      let y := Exp.unpack T.ty x'
      let p := T.packVals y v
      (.path ((Value.path p.2).res c.pr), .id (.id T (.unpack T.ty (.pack T.ty y)) y p.1 v)
        (Tm.unpackEta T.ty x') (.unpackPack T.ty y) (.path p.2) (.path p.2))
  | _, .ua a b f g h h', _, e =>
      let x := (sem E a e).1
      let y := (sem E b e).1
      (.the fun v => ∃ z, v = .path z ∧ IsUa (a.subst e.tm) (b.subst e.tm) (f.subst e.tm)
          (g.subst e.tm) (h.subst e.tm) (h'.subst e.tm) x y (sem E f e).1 z,
        .id .univ (a.subst e.tm) (b.subst e.tm) x y)
  | _, .uaBeta a b f g h h' x, c, e =>
      let y := (sem E b e).1
      let t := x.subst e.tm
      let w := (sem E f e).1.ap t (sem E x e).1
      let p := uaVals (a.subst e.tm) (b.subst e.tm) (f.subst e.tm) (g.subst e.tm) (h.subst e.tm)
        (h'.subst e.tm) t y w
      (.path (w.res c.pr), .id (.ofVal y) (Tm.uaMove (a.subst e.tm) (b.subst e.tm) (f.subst e.tm)
        (g.subst e.tm) (h.subst e.tm) (h'.subst e.tm) t) (.app (f.subst e.tm) t) p.1 w)
  | _, .isSet _ _, _, _ => (.star, .base)
  | _, .nat, _, _ => (.star, .nat)
  | _, .zero, _, _ => (.num 0, .nat)
  | _, .succ n, _, e => (.num ((sem E n e).1.toNat + 1), .nat)
  | _, .natRec C z s n, c, e =>
      let F : SndCode c := fun _ ρ t x => (sem E C ((e.res ρ).cons t x .nat)).2
      let R : RecursionVals c := ⟨C.subst (lift e.tm), z.subst e.tm, s.subst (lift (lift e.tm)), F,
        (sem E z e).1, fun _ ρ t x r v =>
          (sem E s (((e.res ρ).cons t x .nat).cons r v (F _ ρ t x))).1⟩
      let x := (sem E n e).1
      (R.val x.toNat (n.subst e.tm), F c (.id c) (n.subst e.tm) x)
  | _, .zeroBeta C z s, c, e =>
      let F : SndCode c := fun _ ρ t x => (sem E C ((e.res ρ).cons t x .nat)).2
      let R : RecursionVals c := ⟨C.subst (lift e.tm), z.subst e.tm, s.subst (lift (lift e.tm)), F,
        (sem E z e).1, fun _ ρ t x r v =>
          (sem E s (((e.res ρ).cons t x .nat).cons r v (F _ ρ t x))).1⟩
      (R.zeroPath, .id (F c (.id c) .zero (.num 0)) (.natRec R.mot R.zero R.succ .zero) R.zero
        (R.val 0 .zero) R.zeroVal)
  | _, .succBeta C z s n, c, e =>
      let F : SndCode c := fun _ ρ t x => (sem E C ((e.res ρ).cons t x .nat)).2
      let R : RecursionVals c := ⟨C.subst (lift e.tm), z.subst e.tm, s.subst (lift (lift e.tm)), F,
        (sem E z e).1, fun _ ρ t x r v =>
          (sem E s (((e.res ρ).cons t x .nat).cons r v (F _ ρ t x))).1⟩
      let k := (sem E n e).1.toNat
      let n' := n.subst e.tm
      (R.succPath k n', .id (F c (.id c) (.succ n') (.num (k + 1)))
        (.natRec R.mot R.zero R.succ (.succ n'))
          (R.succ.subst (inst₂ n' (.natRec R.mot R.zero R.succ n'))) (R.val (k + 1) (.succ n'))
            (R.nextVal k n'))
  | _, .split A B C h s, _, e =>
      let w := sem E (Tm.splitVal A B C h s) e
      ((Value.backLink w.2 ((Exp.split A B C h s).subst e.tm) ((Tm.splitVal A B C h s).subst e.tm)
        ((Tm.splitPath A B C h s).subst e.tm) w.1).1, w.2)
  | _, .splitBeta A B C h a b, _, e =>
      let p := Exp.pair B a b
      let s := (Exp.split A B C h p).subst e.tm
      let t := (Tm.splitVal A B C h p).subst e.tm
      let q := (Tm.splitPath A B C h p).subst e.tm
      let w := sem E (Tm.splitVal A B C h p) e
      let v := Value.backLink w.2 s t q w.1
      let r := sem E (Tm.splitMid A B C h a b)
        ((e.cons s v.1 w.2).cons q (.path v.2) (.id w.2 s t v.1 w.1))
      let I := Code.id w.2 s ((Tm.at₂ h a b).subst e.tm) v.1 (sem E (Tm.at₂ h a b) e).1
      (I.move ((Tm.splitRound A B C h a b).subst e.tm) ((Exp.splitBeta A B C h a b).subst e.tm)
        ((Tm.splitStep A B C h a b).subst e.tm) r.1, I)
termination_by _ t => (t.depth fun _ => 0, sizeOf t)
decreasing_by all_goals smaller

/-! ## The equations of the recursion -/

section Equations

variable (E : EdgeVals S) (e : Asg c)

/-- The value of a term. -/
noncomputable abbrev val {k : Kind} (t : Exp S k) (e : Asg c) : Value c := (sem E t e).1

/-- The code of a type, or of the type of a term. -/
noncomputable abbrev code {k : Kind} (t : Exp S k) (e : Asg c) : Code c := (sem E t e).2

/-- The codes of `B`, with one more variable of a type with the code `T`. -/
noncomputable def sndCode (B : Ty S) (T : Code c) (e : Asg c) : SndCode c :=
  fun _ ρ t x => code E B ((e.res ρ).cons t x (T.res ρ))

/-- The family of the type `C`, with one more end and path from `a`, for terms `a` and `C` with
free variables. -/
noncomputable def semFamily (C : Ty S) (a : Tm S) (e : Asg c) : Family c :=
  jFamily (code E a e) (a.subst e.tm) (val E a e) (C.subst (lift (lift e.tm)))
    fun _ ρ y q vy vq => code E C (e.path (code E a e) (a.subst e.tm) (val E a e) ρ y q vy vq)

/-- The values for `pair B a b`. -/
noncomputable def semPair (B : Ty S) (a b : Tm S) (e : Asg c) : PairVals c :=
  pairVals (code E a e) (B.subst (lift e.tm)) (sndCode E B (code E a e) e) (a.subst e.tm)
    (b.subst e.tm) (val E a e) (val E b e)

theorem sem_base : sem E .base e = (.star, .base) := by rw [sem]

theorem sem_fam (F : S.Sym) (a : Tm S) : sem E (.fam F a) e = (.star, .fam F (a.subst e.tm)) := by
  rw [sem]

theorem sem_sig (A B : Ty S) : sem E (.sig A B) e =
    (.star, .sig (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e)) := by
  rw [sem]; rfl

theorem sem_id (A : Ty S) (a b : Tm S) : sem E (.id A a b) e =
    (.star, .id (code E A e) (a.subst e.tm) (b.subst e.tm) (val E a e) (val E b e)) := by
  rw [sem]

theorem sem_var (i : Nat) : sem E (.var i) e = (e.val i, e.cod i) := by rw [sem]

theorem sem_vertex (v : X.graph.Vertex) :
    sem E (.vertex v) e = ((vertexVal S v).res (c.toOne v), .base) := by rw [sem]

theorem sem_refl (a : Tm S) : sem E (.refl a) e =
    (reflVal (code E a e) (a.subst e.tm) (val E a e),
      .id (code E a e) (a.subst e.tm) (a.subst e.tm) (val E a e) (val E a e)) := by
  rw [sem]

theorem sem_pair (B : Ty S) (a b : Tm S) : sem E (.pair B a b) e =
    (.pair (semPair E B a b e).fst (semPair E B a b e).snd,
      .sig (code E a e) (B.subst (lift e.tm)) (sndCode E B (code E a e) e)) := by
  rw [sem]; rfl

theorem sem_fst (s : Tm S) : sem E (.fst s) e = ((val E s e).fst, (code E s e).fst) := by rw [sem]

theorem sem_snd (s : Tm S) : sem E (.snd s) e =
    ((val E s e).snd, (code E s e).snd (.fst (s.subst e.tm)) (val E s e).fst) := by rw [sem]

theorem sem_J (C : Ty S) (a d b p : Tm S) : sem E (.J C a d b p) e =
    (jVal (semFamily E C a e) (d.subst e.tm) (val E d e) (b.subst e.tm) (p.subst e.tm)
        (val E p e).link,
      (semFamily E C a e).fam c (.id c) (b.subst e.tm) (p.subst e.tm) (val E b e) (val E p e)) := by
  rw [sem]; rfl

theorem sem_fstBeta (B : Ty S) (a b : Tm S) : sem E (.fstBeta B a b) e =
    (.path (semPair E B a b e).fstLink,
      .id (code E a e) (.fst (.pair (B.subst (lift e.tm)) (a.subst e.tm) (b.subst e.tm)))
        (a.subst e.tm) (semPair E B a b e).fst (val E a e)) := by
  rw [sem]; rfl

theorem sem_sndBeta (B : Ty S) (a b : Tm S) : sem E (.sndBeta B a b) e =
    (.path (semPair E B a b e).sndLink,
      .id (sndCode E B (code E a e) e c (.id c) (a.subst e.tm) (val E a e))
        ((Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))).subst e.tm)
        (b.subst e.tm)
        (jVal (sndFamily (code E a e) (B.subst (lift e.tm)) (sndCode E B (code E a e) e)
            ((Exp.fst (.pair B a b)).subst e.tm) (semPair E B a b e).fst)
          ((Exp.snd (.pair B a b)).subst e.tm) (semPair E B a b e).snd (a.subst e.tm)
          ((Exp.fstBeta B a b).subst e.tm) (semPair E B a b e).fstLink) (val E b e)) := by
  rw [sem, Tm.transport_subst]; rfl

theorem sem_jBeta (C : Ty S) (a d : Tm S) : sem E (.jBeta C a d) e =
    (jBetaVal (semFamily E C a e) (d.subst e.tm) (val E d e),
      .id ((semFamily E C a e).fam c (.id c) (a.subst e.tm) (.refl (a.subst e.tm)) (val E a e)
          (reflVal (code E a e) (a.subst e.tm) (val E a e)))
        ((Exp.J C a d a (.refl a)).subst e.tm) (d.subst e.tm)
        (jVal (semFamily E C a e) (d.subst e.tm) (val E d e) (a.subst e.tm)
          (.refl (a.subst e.tm)) (reflVal (code E a e) (a.subst e.tm) (val E a e)).link)
        (val E d e)) := by
  rw [sem]; rfl

theorem sem_rel {v w : X.graph.Vertex} (p q : BasePath X.graph v w) : sem E (.rel p q) e =
    (.path ((val E (quote S q) e).res c.pr), .id (code E (quote S q) e) (quote S p) (quote S q)
      (val E (quote S p) e) (val E (quote S q) e)) := by
  rw [sem]

theorem sem_fnExtRefl (A B : Ty S) (f : Tm S) : sem E (.fnExtRefl A B f) e =
    (.path ((val E (.refl f) e).res c.pr), .id (code E (.refl f) e)
      ((Exp.fnExt A B f f (Tm.reflFam A B f)).subst e.tm) ((Exp.refl f).subst e.tm)
      (val E (.fnExt A B f f (Tm.reflFam A B f)) e) (val E (.refl f) e)) := by
  rw [sem]

theorem sem_triangle (A P B : Ty S) (h s : Tm S) : sem E (.triangle A P B h s) e =
    (.path ((val E (Tm.obsBeta P B h s) e).res c.pr), .id (code E (Tm.obsBeta P B h s) e)
      ((Tm.obsEta A P B h s).subst e.tm) ((Tm.obsBeta P B h s).subst e.tm)
      (val E (Tm.obsEta A P B h s) e) (val E (Tm.obsBeta P B h s) e)) := by
  rw [sem]

/-- The family of the path induction over the eta step. -/
noncomputable def etaFamily (A B : Ty S) (s : Tm S) (e : Asg c) : Family c :=
  semFamily E (Tm.mapMot (.sig A B) (Tm.onPair (Tm.pairVars B)) (Tm.eta B s)) (Tm.eta B s) e

theorem sem_pairEta (A B : Ty S) (s : Tm S) : sem E (.pairEta A B s) e =
    (.the fun v => ∃ z, v = .path z ∧ IsEta (code E (.sig A B) e) (etaFamily E A B s e)
        ((Tm.etaStart B s).subst e.tm) (val E (Tm.etaStart B s) e) (s.subst e.tm)
        ((Exp.pairEta A B s).subst e.tm) (val E s e)
        (code E (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s) e)
        ((Tm.obsBeta (.sig A B) B (Tm.pairVars B) s).subst e.tm)
        ((Exp.triangle A (.sig A B) B (Tm.pairVars B) s).subst e.tm)
        (val E (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s) e) z,
      .id (code E (.sig A B) e) ((Tm.eta B s).subst e.tm) (s.subst e.tm)
        (val E (Tm.eta B s) e) (val E s e)) := by
  rw [sem]; rfl

theorem sem_pi (A B : Ty S) : sem E (.pi A B) e =
    (.star, .pi (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e)) := by
  rw [sem]; rfl

/-- The values of `b`, with one more variable of a type with the code `T`. -/
noncomputable def sndVal (b : Tm S) (T : Code c) (e : Asg c) (c' : Stage S) (ρ : Map c' c)
    (t : Tm S) (x : Value c') : Value c' := val E b ((e.res ρ).cons t x (T.res ρ))

theorem sem_lam (A B : Ty S) (b : Tm S) : sem E (.lam A B b) e =
    (lamVal (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e) (A.subst e.tm)
        (b.subst (lift e.tm)) (sndVal E b (code E A e) e),
      .pi (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e)) := by
  rw [sem]; rfl

theorem sem_app (f a : Tm S) : sem E (.app f a) e =
    ((val E f e).ap (a.subst e.tm) (val E a e), (code E f e).cod (a.subst e.tm) (val E a e)) := by
  rw [sem]

/-- The assignment with the variable `a`. -/
noncomputable abbrev instAsg (a : Tm S) (e : Asg c) : Asg c :=
  e.cons (a.subst e.tm) (val E a e) (code E a e)

/-- The values for `lamBeta b a`. -/
noncomputable def semBeta (b a : Tm S) (e : Asg c) : Value c × Value c.sq :=
  betaVals (code E b (instAsg E a e)) (b.subst (lift e.tm)) (a.subst e.tm)
    (val E b (instAsg E a e))

theorem sem_lamBeta (b a : Tm S) : sem E (.lamBeta b a) e =
    (.path (semBeta E b a e).2, .id (code E b (instAsg E a e))
      (.app (Tm.lamOf c.world (b.subst (lift e.tm)) (a.subst e.tm)) (a.subst e.tm))
      ((b.subst (lift e.tm)).subst (inst (a.subst e.tm))) (semBeta E b a e).1
      (val E b (instAsg E a e))) := by
  rw [sem]; rfl

/-- The rule for the values of extensionality, at the newest variable. -/
abbrev extTri (A B : Ty S) (f f' h : Tm S) : Tm S :=
  .fnExtBeta A.wk B.wkUnder f.wk f'.wk h.wk (.var 0)

/-- `t` is the path of the value rule for `fnExt A B f f' h`, at the newest variable. -/
abbrev IsTri (A B : Ty S) (f f' h : Tm S) (e : Asg c) (t : Tm S) : Prop :=
  c.world.ValueRule (A.wk.subst e.tm) (B.wkUnder.subst (lift e.tm)) (f.wk.subst e.tm)
    (f'.wk.subst e.tm) (h.wk.subst e.tm) (e.tm 0) t

/-- What the value `z` of `fnExt A B f f' h` satisfies at an argument. -/
def ExtAt (A B : Ty S) (f f' h : Tm S) (e : Asg c) (z : Value c.sq) : Prop :=
  ∃ t, IsTri A B f f' h e t ∧ IsExt (semFamily E (Tm.mapMot B Tm.argApp f.wk) f.wk e)
    ((Exp.refl (.app f.wk (.var 0))).subst e.tm) (val E (.refl (.app f.wk (.var 0))) e)
    (f'.wk.subst e.tm) ((Exp.fnExt A B f f' h).wk.subst e.tm) (code E (.app h.wk (.var 0)) e)
    ((Exp.app h.wk (.var 0)).subst e.tm) t (val E (.app h.wk (.var 0)) e) z

/-- What the value `z` of `fnExt A B f f' h` satisfies. -/
def ExtSpec (A B : Ty S) (f f' h : Tm S) (e : Asg c) (z : Value c.sq) : Prop :=
  (Code.id (code E (.pi A B) e) (f.subst e.tm) (f'.subst e.tm) (val E f e) (val E f' e)).Rt c
      (.id c) ((Exp.fnExt A B f f' h).subst e.tm) (.path z) ∧
    ∀ (c' : Stage S) (ρ : Map c' c) (a : Tm S) (v : Value c'), (code E A e).Rt c' ρ a v →
      ExtAt E A B f f' h ((e.res ρ).cons a v ((code E A e).res ρ)) (z.res ρ.sq)

theorem sem_fnExt (A B : Ty S) (f f' h : Tm S) : sem E (.fnExt A B f f' h) e =
    (.the fun v => ∃ z, v = .path z ∧ ExtSpec E A B f f' h e z,
      .id (code E (.pi A B) e) (f.subst e.tm) (f'.subst e.tm) (val E f e) (val E f' e)) := by
  rw [sem]; rfl

theorem sem_fnExtBeta (A B : Ty S) (f f' h a : Tm S) : sem E (.fnExtBeta A B f f' h a) e =
    (.path ((val E (.app h a) e).res c.pr), .id (code E (.app h a) e)
      ((Tm.valueAt B f f' (.fnExt A B f f' h) a).subst e.tm) ((Exp.app h a).subst e.tm)
      (val E (Tm.valueAt B f f' (.fnExt A B f f' h) a) e) (val E (.app h a) e)) := by
  rw [sem]

theorem sem_fnExtEta (A B : Ty S) (f f' p : Tm S) : sem E (.fnExtEta A B f f' p) e =
    (.path ((val E p e).res c.pr), .id (code E p e)
      ((Exp.fnExt A B f f' (Tm.values A B f f' p)).subst e.tm) (p.subst e.tm)
        (val E (.fnExt A B f f' (Tm.values A B f f' p)) e) (val E p e)) := by
  rw [sem]

theorem sem_fnExtTriangle (A B : Ty S) (f f' p a : Tm S) :
    sem E (.fnExtTriangle A B f f' p a) e =
      (.path ((val E (Tm.extEtaBeta A B f f' p a) e).res c.pr),
        .id (code E (Tm.extEtaBeta A B f f' p a) e) ((Tm.extEta A B f f' p a).subst e.tm)
          ((Tm.extEtaBeta A B f f' p a).subst e.tm) (val E (Tm.extEta A B f f' p a) e)
            (val E (Tm.extEtaBeta A B f f' p a) e)) := by
  rw [sem]

theorem sem_fnExtReflTriangle (A B : Ty S) (f a : Tm S) :
    sem E (.fnExtReflTriangle A B f a) e =
      (.path ((val E (Tm.valueRuleRefl A B f a) e).res c.pr),
        .id (code E (Tm.valueRuleRefl A B f a) e)
          ((Exp.fnExtBeta A B f f (Tm.reflFam A B f) a).subst e.tm)
          ((Tm.valueRuleRefl A B f a).subst e.tm)
            (val E (.fnExtBeta A B f f (Tm.reflFam A B f) a) e)
              (val E (Tm.valueRuleRefl A B f a) e)) := by
  rw [sem]

theorem sem_nat : sem E .nat e = (.star, .nat) := by rw [sem]

theorem sem_zero : sem E .zero e = (.num 0, .nat) := by rw [sem]

theorem sem_succ (n : Tm S) : sem E (.succ n) e = (.num ((val E n e).toNat + 1), .nat) := by
  rw [sem]

/-- The data of the recursion with the terms `z` and `s`. -/
noncomputable def semRec (C : Ty S) (z s : Tm S) (e : Asg c) : RecursionVals c where
  mot := C.subst (lift e.tm)
  zero := z.subst e.tm
  succ := s.subst (lift (lift e.tm))
  fam := sndCode E C .nat e
  zeroVal := val E z e
  succVal _ ρ t x r v :=
    val E s (((e.res ρ).cons t x .nat).cons r v (sndCode E C .nat e _ ρ t x))

theorem sem_natRec (C : Ty S) (z s n : Tm S) : sem E (.natRec C z s n) e =
    ((semRec E C z s e).val (val E n e).toNat (n.subst e.tm),
      sndCode E C .nat e c (.id c) (n.subst e.tm) (val E n e)) := by
  rw [sem]; rfl

theorem sem_zeroBeta (C : Ty S) (z s : Tm S) : sem E (.zeroBeta C z s) e =
    ((semRec E C z s e).zeroPath, .id (sndCode E C .nat e c (.id c) .zero (.num 0))
      ((Exp.natRec C z s .zero).subst e.tm) (z.subst e.tm) ((semRec E C z s e).val 0 .zero)
        (val E z e)) := by
  rw [sem]; rfl

theorem sem_succBeta (C : Ty S) (z s n : Tm S) : sem E (.succBeta C z s n) e =
    ((semRec E C z s e).succPath (val E n e).toNat (n.subst e.tm),
      .id (sndCode E C .nat e c (.id c) (.succ (n.subst e.tm)) (.num ((val E n e).toNat + 1)))
        ((Exp.natRec C z s (.succ n)).subst e.tm)
        ((s.subst (lift (lift e.tm))).subst (inst₂ (n.subst e.tm)
          ((Exp.natRec C z s n).subst e.tm)))
        ((semRec E C z s e).val ((val E n e).toNat + 1) (.succ (n.subst e.tm)))
        ((semRec E C z s e).nextVal (val E n e).toNat (n.subst e.tm))) := by
  rw [sem]; rfl

/-- The value of `split A B C h s` and the link of the path to the derived rule. -/
noncomputable def semSplit (A B C : Ty S) (h s : Tm S) (e : Asg c) : Value c × Value c.sq :=
  Value.backLink (code E (Tm.splitVal A B C h s) e) ((Exp.split A B C h s).subst e.tm)
    ((Tm.splitVal A B C h s).subst e.tm) ((Tm.splitPath A B C h s).subst e.tm)
    (val E (Tm.splitVal A B C h s) e)

theorem sem_split (A B C : Ty S) (h s : Tm S) : sem E (.split A B C h s) e =
    ((semSplit E A B C h s e).1, code E (Tm.splitVal A B C h s) e) := by
  rw [sem]; rfl

/-- The code of the paths from `split A B C h s` to the derived rule. -/
noncomputable def splitCode (A B C : Ty S) (h s : Tm S) (e : Asg c) : Code c :=
  .id (code E (Tm.splitVal A B C h s) e) ((Exp.split A B C h s).subst e.tm)
    ((Tm.splitVal A B C h s).subst e.tm) (semSplit E A B C h s e).1
    (val E (Tm.splitVal A B C h s) e)

/-- The assignment with `split A B C h s` and the path to the derived rule. -/
noncomputable def splitAsg (A B C : Ty S) (h s : Tm S) (e : Asg c) : Asg c :=
  (e.cons ((Exp.split A B C h s).subst e.tm) (semSplit E A B C h s e).1
    (code E (Tm.splitVal A B C h s) e)).cons ((Tm.splitPath A B C h s).subst e.tm)
      (.path (semSplit E A B C h s e).2) (splitCode E A B C h s e)

/-- The code of the type of `splitBeta A B C h a b`. -/
noncomputable def splitBetaCode (A B C : Ty S) (h a b : Tm S) (e : Asg c) : Code c :=
  .id (code E (Tm.splitVal A B C h (.pair B a b)) e)
    ((Exp.split A B C h (.pair B a b)).subst e.tm) ((Tm.at₂ h a b).subst e.tm)
    (semSplit E A B C h (.pair B a b) e).1 (val E (Tm.at₂ h a b) e)

theorem sem_splitBeta (A B C : Ty S) (h a b : Tm S) : sem E (.splitBeta A B C h a b) e =
    ((splitBetaCode E A B C h a b e).move ((Tm.splitRound A B C h a b).subst e.tm)
        ((Exp.splitBeta A B C h a b).subst e.tm) ((Tm.splitStep A B C h a b).subst e.tm)
        (val E (Tm.splitMid A B C h a b) (splitAsg E A B C h (.pair B a b) e)),
      splitBetaCode E A B C h a b e) := by
  rw [sem]; rfl

end Equations

end Values

end ComputationalPaths.DependentPath
