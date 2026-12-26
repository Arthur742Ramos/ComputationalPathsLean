/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.ValueRulesCell

/-!
# The interpretation, as a relation between terms and values

`Ev I ρ t v` says that the raw expression `t` has the value `v` in the environment `ρ`.  It is an
inductive relation, because the value of a term is defined only when the types fit.

An interpretation `Interp` has a base with points for the vertices, paths for the edges and
squares for the relations, and four twists: of the eta step for pairs, of extensionality, of the
step `packUnpack` and of the value rule `fnExtBeta`.  The first three are used only at types of
paths in the base, and the last one only for functions to the base.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
section
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G}

/-- The data of an interpretation: a base with points, paths and squares for the vertices, edges
and relations, and twists for four of the steps. -/
structure Interp (G : Graph.{u}) where
  B : Fm.{v} St.one
  vtx : G.Vertex → B.fam id
  edge : {a b : G.Vertex} → G.Edge a b → B.fam (id ∘ pr)
  edge0 : ∀ {a b : G.Vertex} (e : G.Edge a b), B.res (side false id) (edge e) = vtx a
  edge1 : ∀ {a b : G.Vertex} (e : G.Edge a b), B.res (side true id) (edge e) = vtx b
  rel : {a b : G.Vertex} → (p q : BasePath G a b) → B.fam (id ∘ pr ∘ pr)
  tP : Tw B
  tF : Tw B
  tC : Tw B
  tV : Tw B
  tE : Tw B

namespace Interp
variable (I : Interp.{u, v} G)

/-- The map to the point. -/
@[reducible] def bang (K : St) : K → St.one := fun _ => ()

/-- The base over a stage. -/
def base (K : St) : T.{v + 1} K := T.atom (I.B.ulift.sub (bang K))

theorem base_sub (f : L → K) : (I.base K).sub f = I.base L := rfl

/-- A twist of the base over a stage. -/
def bt (t : Tw I.B) (K : St) : Tw (I.base K).fm where
  op := fun r s a => ⟨t.op r s a.down⟩
  res := fun f _ r s a => congrArg ULift.up (t.res f r s a.down)
  left := fun r s a h => congrArg ULift.up (t.left r s a.down h)
  right := fun r s a h => congrArg ULift.up (t.right r s a.down h)

/-- A vertex. -/
def pt (a : G.Vertex) (K : St) : Sec (I.base K).fm.toPre where
  val := fun {L} _ => ⟨I.B.res (bang L) (I.vtx a)⟩
  res := fun _ _ => congrArg ULift.up (I.B.res_res _ _ _)

/-- An edge. -/
def ed {a b : G.Vertex} (e : G.Edge a b) (K : St) :
    Sec ((I.base K).path (I.pt a K) (I.pt b K)).fm.toPre where
  val := fun {L} _ => ⟨⟨I.B.res (up (bang L)) (I.edge e)⟩,
    congrArg ULift.up ((I.B.res_res _ _ _).trans
    ((I.B.res_res (side false id) (bang L) _).symm.trans
      (congrArg (I.B.res (bang L)) (I.edge0 e)))),
    congrArg ULift.up ((I.B.res_res _ _ _).trans ((I.B.res_res (side true id) (bang L) _).symm.trans
      (congrArg (I.B.res (bang L)) (I.edge1 e))))⟩
  res := fun _ _ => Subtype.ext (congrArg ULift.up (I.B.res_res _ _ _))
end Interp

/-- The type with one element. -/
def T.unit (K : St) : T.{u} K := T.atom
  { fam := fun _ => PUnit
    res := fun _ _ a => a
    res_id := fun _ => rfl
    res_res := fun _ _ _ _ => rfl
    comp := fun _ _ _ _ => ⟨⟩
    ext := fun _ _ _ _ _ _ _ => rfl
    nat := fun _ _ _ _ _ _ => rfl }

/-- The element of the type with one element. -/
def star (K : St) : Sec (T.unit.{u} K).fm.toPre := ⟨fun _ => ⟨⟩, fun _ _ => rfl⟩

/-- The type of natural numbers: the same numbers at every stage. -/
def T.nat (K : St) : T.{u} K := T.atom
  { fam := fun _ => ULift Nat
    res := fun _ _ n => n
    res_id := fun _ => rfl
    res_res := fun _ _ _ _ => rfl
    comp := fun _ _ e s => s.at' (side e _root_.id) (.inr fun _ => rfl)
    ext := fun γ χ e s M f m => by
      have h : ∀ i, χ.mem (pr ∘ side i f) := fun _ => m
      have m' : (χ.box e).mem (up f) := .inl (χ.comp pr m)
      exact (s.res (side e _root_.id) f _ (.inr fun _ => rfl)).trans
        ((s.res (up f) (side e _root_.id) m' _).symm.trans
          (s.res (up f) (side (!e) _root_.id) m' _))
    nat := fun _ _ _ s _ g => s.res _ g _ _ }

/-- A number. -/
def num (n : Nat) : Sec (T.nat.{u} K).fm.toPre := ⟨fun _ => ⟨n⟩, fun _ _ => rfl⟩

theorem num_inj {m n : Nat} (h : Dv.mk (T.nat.{u} K) (num m) = ⟨T.nat K, num n⟩) : m = n :=
  congrArg (fun s : Sec (T.nat.{u} K).fm.toPre => (s.val id).down) (Dv.inj h)

/-- Every section of the type of numbers is a number. -/
theorem exists_num (s : Sec (T.nat.{u} K).fm.toPre) : ∃ n, s = num n :=
  ⟨(s.val id).down, Sec.ext rfl⟩

/-- The twisted path. -/
noncomputable def Act.pathT {X : T.{u} K} (t : Act X.fm) {a b : Sec X.fm.toPre}
    (p : Sec (X.path a b).fm.toPre) :
    Sec (X.path a b).fm.toPre := t.path p

/-- The values of types and of terms. -/
@[reducible] def Val (K : St) : Kind → Type (u + 1)
  | .ty => T.{u} K
  | .tm => Dv.{u} K

/-- Change of stage for values. -/
@[reducible] def Val.sub {K L : St} (f : L → K) : {k : Kind} → Val.{u} K k → Val.{u} L k
  | .ty, X => T.sub X f
  | .tm, a => Dv.sub a f

/-- Environments. -/
abbrev Env (K : St) := Nat → Dv.{u} K

/-- Change of stage for environments. -/
@[reducible] def Env.sub (ρ : Env.{u} K) (f : L → K) : Env.{u} L := fun i => (ρ i).sub f

/-- The extended environment. -/
@[reducible] def ext (ρ : Env.{u} K) (X : T.{u} K) (f : L → K) (a : X.el f) : Env.{u} L :=
  cons ((X.sub f).dv a) (ρ.sub f)

/-- The environment for the motive of a path induction. -/
noncomputable def extP (ρ : Env.{u} K) {X : T.{u} K} {a b : Sec X.fm.toPre}
    (p : Sec (X.path a b).fm.toPre) : Env.{u} (St.dbl K) :=
  cons ⟨_, conn p⟩ (cons ⟨X.sub pr, line (X := X.fm) p⟩ (ρ.sub pr))

/-- The base, by its form. -/
def isB : {k : Kind} → Exp S k → Bool
  | _, .base => true
  | _, _ => false

/-- The paths of the base, by their form. -/
def isPB : {k : Kind} → Exp S k → Bool
  | _, .id A _ _ => isB A
  | _, _ => false

end

variable {G : Graph.{u}} {S : Families.{u} G} (I : Interp.{u, v} G)

/-- **The interpretation**: `Ev I ρ t v` says that `t` has the value `v`. -/
inductive Ev : {K : St} → {k : Kind} → Env.{v + 1} K → Exp S k → Val.{v + 1} K k → Prop
  | base {K : St} {ρ : Env K} : Ev (k := .ty) ρ .base (I.base K)
  | fam {K : St} {ρ : Env K} {F a} : Ev (k := .ty) ρ (.fam F a) (T.unit K)
  | sig {K : St} {ρ : Env K} {A B} {X : T K} {Y : TFam X} : Ev (k := .ty) ρ A X →
      (∀ {L : St} (f : L → K) (u : X.el f), Ev (k := .ty) (ext ρ X f u) B (Y.at' f u)) →
      Ev (k := .ty) ρ (.sig A B) (X.sig Y)
  | pi {K : St} {ρ : Env K} {A B} {X : T K} {Y : TFam X} : Ev (k := .ty) ρ A X →
      (∀ {L : St} (f : L → K) (u : X.el f), Ev (k := .ty) (ext ρ X f u) B (Y.at' f u)) →
      Ev (k := .ty) ρ (.pi A B) (X.pi Y)
  | id {K : St} {ρ : Env K} {A a b} {X : T K} {a' b' : Sec X.fm.toPre} : Ev (k := .ty) ρ A X →
      Ev (k := .tm) ρ a ⟨X, a'⟩ → Ev (k := .tm) ρ b ⟨X, b'⟩ →
      Ev (k := .ty) ρ (.id A a b) (X.path a' b')
  | univ {K : St} {ρ : Env K} : Ev (k := .ty) ρ .univ (T.univ.{v} K)
  | el {K : St} {ρ : Env K} {a} {A : Fm.{v} K} : Ev (k := .tm) ρ a ⟨T.univ K, scode A⟩ →
      Ev (k := .ty) ρ (.el a) (T.elt A)
  | var {K : St} {ρ : Env K} {i} : Ev (k := .tm) ρ (.var i) (ρ i)
  | vertex {K : St} {ρ : Env K} {a} : Ev (k := .tm) ρ (.vertex a) ⟨I.base K, I.pt a K⟩
  | point {K : St} {ρ : Env K} {F a} {x : S.Pt F a} : Ev (k := .tm) ρ (.point x) ⟨T.unit K, star K⟩
  | edge {K : St} {ρ : Env K} {a b} {e : G.Edge a b} : Ev (k := .tm) ρ (.edge e) ⟨_, I.ed e K⟩
  | rel {K : St} {ρ : Env K} {a b} {p q : BasePath G a b}
      {p' q' : Sec ((I.base K).path (I.pt a K) (I.pt b K)).fm.toPre}
      (c : Sec (((I.base K).path (I.pt a K) (I.pt b K)).path p' q').fm.toPre) :
      Ev (k := .tm) ρ (quote S p) ⟨_, p'⟩ → Ev (k := .tm) ρ (quote S q) ⟨_, q'⟩ →
      (c.val id).1.1 = ⟨I.B.res (up (up (Interp.bang K))) (I.rel p q)⟩ →
      Ev (k := .tm) ρ (.rel p q) ⟨_, c⟩
  | over {K : St} {ρ : Env K} {F a b} {e : G.Edge a b} {x : S.Pt F a} {y : S.Pt F b} :
      Ev (k := .tm) ρ (.over e x y)
        ⟨(T.unit K).path (star K) (star K), kon (star K)⟩
  | refl {K : St} {ρ : Env K} {a} {X : T K} {a' : Sec X.fm.toPre} : Ev (k := .tm) ρ a ⟨X, a'⟩ →
      Ev (k := .tm) ρ (.refl a) ⟨X.path a' a', kon a'⟩
  | pair {K : St} {ρ : Env K} {B a b} {X : T K} {Y : TFam X} {a' : Sec X.fm.toPre}
      {b' : Sec (Y.at' id (a'.val id)).fm.toPre} : Ev (k := .tm) ρ a ⟨X, a'⟩ →
      (∀ {L : St} (f : L → K) (u : X.el f), Ev (k := .ty) (ext ρ X f u) B (Y.at' f u)) →
      Ev (k := .tm) ρ b ⟨_, b'⟩ → Ev (k := .tm) ρ (.pair B a b) ⟨X.sig Y, spair Y a' b'⟩
  | fst {K : St} {ρ : Env K} {s} {X : T K} {Y : TFam X} {s' : Sec (X.sig Y).fm.toPre} :
      Ev (k := .tm) ρ s ⟨X.sig Y, s'⟩ → Ev (k := .tm) ρ (.fst s) ⟨X, sfst s'⟩
  | snd {K : St} {ρ : Env K} {s} {X : T K} {Y : TFam X} {s' : Sec (X.sig Y).fm.toPre} :
      Ev (k := .tm) ρ s ⟨X.sig Y, s'⟩ → Ev (k := .tm) ρ (.snd s) (ssnd s')
  | J {K : St} {ρ : Env K} {C a d b p} {X : T K} {a' b' : Sec X.fm.toPre}
      {p' : Sec (X.path a' b').fm.toPre}
      {Z : T (St.dbl K)} {d' : Sec (Z.sub (side false id)).fm.toPre} :
      Ev (k := .tm) ρ p ⟨_, p'⟩ → Ev (k := .ty) (extP ρ p') C Z → Ev (k := .tm) ρ d ⟨_, d'⟩ →
      Ev (k := .tm) ρ (.J C a d b p) (str Z d')
  | fstBeta {K : St} {ρ : Env K} {B a b} {X : T K} {a' : Sec X.fm.toPre} : Ev
      (k := .tm) ρ a ⟨X, a'⟩ →
      Ev (k := .tm) ρ (.fstBeta B a b) ⟨X.path a' a', kon a'⟩
  | sndBeta {K : St} {ρ : Env K} {B a b} {X : T K} {b' : Sec X.fm.toPre} : Ev
      (k := .tm) ρ b ⟨X, b'⟩ →
      Ev (k := .tm) ρ (.sndBeta B a b) (strp (X.sub pr) (b'.sub pr))
  | jBeta {K : St} {ρ : Env K} {C a d} {X : T K} {d' : Sec X.fm.toPre} : Ev (k := .tm) ρ d ⟨X, d'⟩ →
      Ev (k := .tm) ρ (.jBeta C a d) (strp (X.sub pr) (d'.sub pr))
  | pairEta {K : St} {ρ : Env K} {A B s v} : (isPB A && isB B) = false →
      Ev (k := .tm) ρ (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s) v →
      Ev (k := .tm) ρ (.pairEta A B s) v
  | pairEtaT {K : St} {ρ : Env K} {a b s} {c d : Sec (I.base K).fm.toPre}
      {s₀ s₁ : Sec ((((I.base K).path c d).sig (T.const _ (I.base K)))).fm.toPre}
      {q : Sec ((((I.base K).path c d).sig (T.const _ (I.base K))).path s₀ s₁).fm.toPre} :
      Ev (k := .tm) ρ (Tm.obsBeta (.sig (.id .base a b) .base) .base (Tm.pairVars .base) s) ⟨_, q⟩ →
      Ev (k := .tm) ρ (.pairEta (.id .base a b) .base s)
        ⟨_, (Act.fst (X := (I.base K).path c d) ((I.bt I.tP K).act c d) (I.base K)).pathT q⟩
  | triangle {K : St} {ρ : Env K} {A X B h s} {W : T K} {a b : Sec W.fm.toPre}
      {q : Sec (W.path a b).fm.toPre} : Ev (k := .tm) ρ (.pairEta A B s) ⟨_, q⟩ →
      Ev (k := .tm) ρ (.triangle A X B h s) (unm q)
  | lam {K : St} {ρ : Env K} {A B b} {X : T K} {Y : TFam X} {φ : Sec (X.pi Y).fm.toPre} :
      Ev (k := .ty) ρ A X → (∀ {L : St} (f : L → K) (u : X.el f),
        Ev (k := .tm) (ext ρ X f u) b ((Y.at' f u).dv ((φ.val f).1 id u))) →
      Ev (k := .tm) ρ (.lam A B b) ⟨_, φ⟩
  | app {K : St} {ρ : Env K} {f a} {X : T K} {Y : TFam X} {φ : Sec (X.pi Y).fm.toPre}
      {a' : Sec X.fm.toPre} : Ev (k := .tm) ρ f ⟨_, φ⟩ → Ev (k := .tm) ρ a ⟨X, a'⟩ →
      Ev (k := .tm) ρ (.app f a) (sapp φ a')
  | lamBeta {K : St} {ρ : Env K} {b a} {v : Dv K} {X : T K} {b' : Sec X.fm.toPre} : Ev
      (k := .tm) ρ a v →
      Ev (k := .tm) (cons v ρ) b ⟨X, b'⟩ → Ev (k := .tm) ρ (.lamBeta b a) ⟨_, kon b'⟩
  | fnExt {K : St} {ρ : Env K} {A B f f' h} {X : T K} {Y : TFam X} {φ ψ : Sec (X.pi Y).fm.toPre}
      {η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre} : isPB B = false → Ev (k := .tm) ρ f ⟨_, φ⟩ →
      Ev (k := .tm) ρ f' ⟨_, ψ⟩ → Ev (k := .tm) ρ h ⟨_, η⟩ →
      Ev (k := .tm) ρ (.fnExt A B f f' h) ⟨_, sext η⟩
  | fnExtT {K : St} {ρ : Env K} {A a b f f' h} {X : T K} {c d : Pts X (I.base K)}
      {φ ψ : Sec (X.pi (c.fam d)).fm.toPre} {η : Sec (X.pi (pathFam _ φ ψ)).fm.toPre} :
      Ev (k := .tm) ρ f ⟨_, φ⟩ → Ev (k := .tm) ρ f' ⟨_, ψ⟩ → Ev (k := .tm) ρ h ⟨_, η⟩ →
      Ev (k := .tm) ρ (.fnExt A (.id .base a b) f f' h)
        ⟨_, ((I.bt I.tF K).pi c d).pathT (sext η)⟩
  | fnExtBeta {K : St} {ρ : Env K} {A B f f' h a} {W : T K} {c d : Sec W.fm.toPre}
      {q : Sec (W.path c d).fm.toPre} : isB B = false → Ev (k := .tm) ρ (.app h a) ⟨_, q⟩ →
      Ev (k := .tm) ρ (.fnExtBeta A B f f' h a) (unm q)
  | fnExtBetaT {K : St} {ρ : Env K} {A f f' h a} {c d : Sec (I.base K).fm.toPre}
      {q : Sec ((I.base K).path c d).fm.toPre} {r s : Sec ((I.base K).path c d).fm.toPre}
      {w : Sec (((I.base K).path c d).path r s).fm.toPre} : Ev (k := .tm) ρ (.app h a) ⟨_, q⟩ →
      unm q = ⟨_, w⟩ → Ev (k := .tm) ρ (.fnExtBeta A .base f f' h a)
        ⟨_, ((I.bt I.tV K).act c d).pathT w⟩
  | fnExtRefl {K : St} {ρ : Env K} {A B f} {W : T K} {φ : Sec W.fm.toPre} :
      Ev (k := .tm) ρ f ⟨W, φ⟩ → Ev (k := .tm) ρ (.fnExtRefl A B f) ⟨_, kon (kon φ)⟩
  | fnExtEta {K : St} {ρ : Env K} {A B f f' p} {X : T K} {Y : TFam X}
      {φ ψ : Sec (X.pi Y).fm.toPre} {η' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
      {H : Sec (X.pi (pathFam (pathFam Y φ ψ) η' η)).fm.toPre} : isB B = false →
      Ev (k := .tm) ρ p ⟨_, sext η⟩ → IsUn (.one _) H →
      Ev (k := .tm) ρ (.fnExtEta A B f f' p) ⟨_, sext₂ H⟩
  | fnExtEtaT {K : St} {ρ : Env K} {A f f' p} {X : T K}
      {φ ψ : Sec (X.pi (X.const (I.base K))).fm.toPre}
      {η' η : Sec (X.pi (pathFam (X.const (I.base K)) φ ψ)).fm.toPre}
      {H : Sec (X.pi (pathFam (pathFam (X.const (I.base K)) φ ψ) η' η)).fm.toPre} :
      Ev (k := .tm) ρ p ⟨_, sext η⟩ → IsUn ((I.bt I.tE K).twists φ ψ) H →
      Ev (k := .tm) ρ (.fnExtEta A .base f f' p)
        ⟨_, sext₂ H⟩
  | fnExtTriangle {K : St} {ρ : Env K} {A B f f' p a} {X : T K} {Y : TFam X}
      {φ ψ : Sec (X.pi Y).fm.toPre} {η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
      {a' : Sec X.fm.toPre} : isB B = false → Ev (k := .tm) ρ p ⟨_, sext η⟩ →
      Ev (k := .tm) ρ a ⟨X, a'⟩ → Ev (k := .tm) ρ (.fnExtTriangle A B f f' p a)
        ⟨_, tri (W := Y.at' id (a'.val id)) (.one _) (atp η id (a'.val id))⟩
  | fnExtTriangleT {K : St} {ρ : Env K} {A f f' p a} {X : T K}
      {φ ψ : Sec (X.pi (X.const (I.base K))).fm.toPre}
      {η : Sec (X.pi (pathFam (X.const (I.base K)) φ ψ)).fm.toPre} {a' : Sec X.fm.toPre} :
      Ev (k := .tm) ρ p ⟨_, sext η⟩ → Ev (k := .tm) ρ a ⟨X, a'⟩ →
      Ev (k := .tm) ρ (.fnExtTriangle A .base f f' p a)
        ⟨_, tri (W := I.base K) (((I.bt I.tE K).twists φ ψ).at' id (a'.val id))
          (atp η id (a'.val id))⟩
  | fnExtReflTriangle {K : St} {ρ : Env K} {A B f a} {W : T K} {c : Sec W.fm.toPre} :
      Ev (k := .tm) ρ (.app f a) ⟨W, c⟩ →
      Ev (k := .tm) ρ (.fnExtReflTriangle A B f a) ⟨_, units (un (kon c))⟩
  | code {K : St} {ρ : Env K} {A} {X : T K} (h : X.fm.toPre.IsSmall) : Ev (k := .ty) ρ A X →
      Ev (k := .tm) ρ (.code A) ⟨T.univ K, scode (X.fm.shrink h)⟩
  | pack {K : St} {ρ : Env K} {A a} {X : T K} (h : X.fm.toPre.IsSmall) {a' : Sec X.fm.toPre} :
      Ev (k := .tm) ρ a ⟨X, a'⟩ → Ev (k := .tm) ρ (.pack A a) ⟨_, spack h a'⟩
  | unpack {K : St} {ρ : Env K} {A x} {X : T K} (h : X.fm.toPre.IsSmall)
      {x' : Sec (T.elt (X.fm.shrink h)).fm.toPre} : Ev (k := .ty) ρ A X →
      Ev (k := .tm) ρ x ⟨_, x'⟩ → Ev (k := .tm) ρ (.unpack A x) ⟨_, sunpack h x'⟩
  | unpackPack {K : St} {ρ : Env K} {A a} {X : T K} {a' : Sec X.fm.toPre} : Ev
      (k := .tm) ρ a ⟨X, a'⟩ →
      Ev (k := .tm) ρ (.unpackPack A a) ⟨_, kon a'⟩
  | packUnpack {K : St} {ρ : Env K} {A x} {X : T K} {x' : Sec X.fm.toPre} : isPB A = false →
      Ev (k := .tm) ρ x ⟨X, x'⟩ → Ev (k := .tm) ρ (.packUnpack A x) ⟨_, kon x'⟩
  | packUnpackT {K : St} {ρ : Env K} {a b x} {c d : Sec (I.base K).fm.toPre}
      (h : ((I.base K).path c d).fm.toPre.IsSmall)
      {x' : Sec (T.elt (((I.base K).path c d).fm.shrink h)).fm.toPre} :
      Ev (k := .tm) ρ a ⟨_, c⟩ → Ev (k := .tm) ρ b ⟨_, d⟩ → Ev (k := .tm) ρ x ⟨_, x'⟩ →
      Ev (k := .tm) ρ (.packUnpack (.id .base a b) x)
        ⟨_, (Act.code h ((I.bt I.tC K).act c d)).pathT (kon x')⟩
  | codeTriangle {K : St} {ρ : Env K} {A x} {W : T K} {a b : Sec W.fm.toPre}
      {q : Sec (W.path a b).fm.toPre} : Ev (k := .tm) ρ (.unpackPack A (.unpack A x)) ⟨_, q⟩ →
      Ev (k := .tm) ρ (.codeTriangle A x) (unm q)
  | ua {K : St} {ρ : Env K} {a b f g h h'} {A B : Fm.{v} K}
      {φ : Sec ((T.elt A).pi ((T.elt A).const (T.elt B))).fm.toPre}
      {γ : Sec ((T.elt B).pi ((T.elt B).const (T.elt A))).fm.toPre}
      {η : Sec ((T.elt A).pi ((sround φ γ).fam (T.idp _))).fm.toPre}
      {κ : Sec ((T.elt B).pi ((sround γ φ).fam (T.idp _))).fm.toPre} :
      Ev (k := .tm) ρ a ⟨_, scode A⟩ → Ev (k := .tm) ρ b ⟨_, scode B⟩ →
      Ev (k := .tm) ρ f ⟨_, φ⟩ → Ev (k := .tm) ρ g ⟨_, γ⟩ → Ev (k := .tm) ρ h ⟨_, η⟩ →
      Ev (k := .tm) ρ h' ⟨_, κ⟩ → Ev (k := .tm) ρ (.ua a b f g h h') ⟨_, (sQi φ γ η κ).uaS⟩
  | uaBeta {K : St} {ρ : Env K} {a b f g h h' x} {A B : Fm.{v} K}
      {φ : Sec ((T.elt A).pi ((T.elt A).const (T.elt B))).fm.toPre}
      {γ : Sec ((T.elt B).pi ((T.elt B).const (T.elt A))).fm.toPre}
      {η : Sec ((T.elt A).pi ((sround φ γ).fam (T.idp _))).fm.toPre}
      {κ : Sec ((T.elt B).pi ((sround γ φ).fam (T.idp _))).fm.toPre}
      {x' : Sec (T.elt A).fm.toPre} :
      Ev (k := .tm) ρ a ⟨_, scode A⟩ → Ev (k := .tm) ρ b ⟨_, scode B⟩ →
      Ev (k := .tm) ρ f ⟨_, φ⟩ → Ev (k := .tm) ρ g ⟨_, γ⟩ → Ev (k := .tm) ρ h ⟨_, η⟩ →
      Ev (k := .tm) ρ h' ⟨_, κ⟩ → Ev (k := .tm) ρ x ⟨_, x'⟩ →
      Ev (k := .tm) ρ (.uaBeta a b f g h h' x)
        (strp (T.elt (sQi φ γ η κ).ua) ((sQi φ γ η κ).uaZ x'))
  | nat {K : St} {ρ : Env K} : Ev (k := .ty) ρ .nat (T.nat K)
  | zero {K : St} {ρ : Env K} : Ev (k := .tm) ρ .zero ⟨T.nat K, num 0⟩
  | succ {K : St} {ρ : Env K} {t n} : Ev (k := .tm) ρ t ⟨T.nat K, num n⟩ →
      Ev (k := .tm) ρ (.succ t) ⟨T.nat K, num (n + 1)⟩
  | natRec {K : St} {ρ : Env K} {C z s t n} (r : Nat → Dv K) : Ev (k := .tm) ρ t ⟨T.nat K, num n⟩ →
      Ev (k := .tm) ρ z (r 0) →
      (∀ i, i < n → Ev (k := .tm) (cons (r i) (cons ⟨T.nat K, num i⟩ ρ)) s (r (i + 1))) →
      Ev (k := .tm) ρ (.natRec C z s t) (r n)
  | zeroBeta {K : St} {ρ : Env K} {C z s} {X : T K} {z' : Sec X.fm.toPre} :
      Ev (k := .tm) ρ z ⟨X, z'⟩ → Ev (k := .tm) ρ (.zeroBeta C z s) ⟨_, kon z'⟩
  | succBeta {K : St} {ρ : Env K} {C z s t} {X : T K} {x : Sec X.fm.toPre} :
      Ev (k := .tm) ρ (.natRec C z s (.succ t)) ⟨X, x⟩ →
      Ev (k := .tm) ρ (.succBeta C z s t) ⟨_, kon x⟩
  | split {K : St} {ρ : Env K} {A B C c s v} {X : T K} {Y : TFam X}
      {s' : Sec (X.sig Y).fm.toPre} : Ev (k := .tm) ρ s ⟨X.sig Y, s'⟩ →
      Ev (k := .tm) (cons (ssnd s') (cons ⟨X, sfst s'⟩ ρ)) c v →
      Ev (k := .tm) ρ (.split A B C c s) v
  | splitBeta {K : St} {ρ : Env K} {A B C c a b} {X : T K} {x : Sec X.fm.toPre} :
      Ev (k := .tm) ρ (.split A B C c (.pair B a b)) ⟨X, x⟩ →
      Ev (k := .tm) ρ (.splitBeta A B C c a b) ⟨_, kon x⟩

end ComputationalPaths.DependentPath.Corner
