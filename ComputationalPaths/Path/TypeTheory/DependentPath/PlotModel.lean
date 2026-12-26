/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotFib
import ComputationalPaths.Path.TypeTheory.DependentPath.Triangle

/-!
# A model with spaces: the interpretation

* `Plot.Interp`: what the generators mean, and two *twists*.  The twists change the paths that
  the eta step of pairs and extensionality give.  They matter only in a calculus without the
  triangle rule or without the value rule.
* `Plot.eval`: the interpretation of types and terms, by recursion on the expression.
* `Plot.eval_ren`, `Plot.eval_subst`: renaming and substitution change the environment.
* `Plot.V.unmap`: the path that interprets the triangle rule and the value rule.  Both say that
  mapping a function over a path gives a certain path `e`.  Here mapping gives `e` with waiting
  times, and `unmap` takes these out.
-/

namespace ComputationalPaths.DependentPath

open unitInterval TypedPath Judgement

universe u w

namespace Plot

variable {X : Type w} [Inhabited X]

/-! ## Operations on values and on the meanings of terms -/

/-- The constant path. -/
def V.refl (v : V X) : V X := ⟨.path v.1, fun _ => v.2⟩

omit [Inhabited X] in
@[simp] theorem V.refl_at (v : V X) (i : I) : v.refl.at i = v := rfl
omit [Inhabited X] in
@[simp] theorem V.refl_upto (v : V X) (i : I) : v.refl.upto i = v.refl := rfl

/-- Forget the newest variable. -/
def tl (ρ : Env X) : Env X := fun i => ρ (i + 1)

/-- Act on the older variables only. -/
def lft (f : Env X → Env X) (ρ : Env X) : Env X := cons (ρ 0) (f (tl ρ))

/-- The environment for the end `y` and the path `q`. -/
def at₂ (y q : STm X) (ρ : Env X) : Env X := cons (q ρ) (cons (y ρ) ρ)

/-- The constant path at a term. -/
def sRefl (a : STm X) : STm X := fun ρ => (a ρ).refl

/-- The meaning of `Tm.transport`. -/
def sTransport (B : STy X) (p x : STm X) : STm X := sJ (B.pull tl) x p

/-- The meaning of `Tm.symm`. -/
noncomputable def sSymm (A : STy X) (a p : STm X) : STm X :=
  sJ (((A.pull tl).pull tl).id (fun ρ => ρ 1) fun ρ => a (tl (tl ρ))) (sRefl a) p

/-- The meaning of `Tm.trans`. -/
noncomputable def sTrans (A : STy X) (a p q : STm X) : STm X :=
  sJ (((A.pull tl).pull tl).id (fun ρ => a (tl (tl ρ))) fun ρ => ρ 1) p q

/-- The meaning of `Tm.map`. -/
noncomputable def sMap (Y : STy X) (u a p : STm X) : STm X :=
  sJ (((Y.pull tl).pull tl).id (fun ρ => u (at₂ a (sRefl a) (tl (tl ρ)))) u)
    (sRefl fun ρ => u (at₂ a (sRefl a) ρ)) p

/-- The meaning of `jBeta`. -/
noncomputable def sJBeta (C : STy X) (a d : STm X) : STm X := fun ρ =>
  .path C.sh fun r => C.T (fun _ => at₂ a (sRefl a) ρ) r 1 (d ρ)

/-- The meaning of `Tm.onSnd`. -/
def sOnSnd (h a : STm X) : STm X := fun ρ => h (cons (ρ 1) (cons (a (tl (tl ρ))) (tl (tl ρ))))

/-- The meaning of `Tm.onFst`. -/
def sOnFst (B : STy X) (h z : STm X) : STm X := fun ρ =>
  h (cons (sTransport (B.pull (lft fun ρ => tl (tl ρ))) (fun ρ => ρ 0) (fun ρ => z (tl (tl ρ))) ρ)
    (cons (ρ 1) (tl (tl ρ))))

/-- The meaning of `Tm.map₂`. -/
noncomputable def sMap₂ (Y B : STy X) (h a a' p z q : STm X) : STm X :=
  let z₀ := sTransport B (sRefl a) z
  let z₁ := sTransport B p z
  sTrans Y (fun ρ => h (at₂ a z ρ))
    (sSymm Y (fun ρ => h (at₂ a z₀ ρ)) (sMap Y (sOnSnd h a) z₀ (sJBeta (B.pull tl) a z)))
    (sTrans Y (fun ρ => h (at₂ a z₀ ρ)) (sMap Y (sOnFst B h z) a p) (sMap Y (sOnSnd h a') z₁ q))

/-- The meaning of `Tm.obsBeta`. -/
noncomputable def sObsBeta (Y B : STy X) (h s : STm X) : STm X :=
  sMap₂ Y B h (fun ρ => (s ρ).fst) (fun ρ => (s ρ).fst) (sRefl fun ρ => (s ρ).fst)
    (fun ρ => (s ρ).snd) (sJBeta (B.pull tl) (fun ρ => (s ρ).fst) fun ρ => (s ρ).snd)

/-- How far a path that is applied to a function has come at the time `τ`. -/
noncomputable def late (τ : I) : I := cl (3 * τ - 2)

/-- The time to which the value at the time `τ` has been carried. -/
noncomputable def dip (τ : I) : I := cl (max (1 - 3 * (τ : ℝ)) (3 * τ - 2))

/-- The path between `Tm.map` along `q` and the path that it computes to.  Here `e` gives the
values of the path. -/
noncomputable def V.unmap (Y : STy X) (ρ : Env X) (e : I → V X) : V X :=
  .path (.path Y.sh) fun r => .path Y.sh fun τ =>
    Y.T (fun _ => ρ) (dip τ) (cl ((1 - r) + r * dip τ)) (e (cl ((1 - r) * late τ + r * τ)))

/-! ## Interpretations -/

variable {G : Graph.{u}}

/-- What the generators mean. -/
structure Interp (G : Graph.{u}) (X : Type w) where
  /-- The space of points of the base. -/
  space : PlotSpace X
  /-- The point of a vertex. -/
  vertex : G.Vertex → X
  /-- The path of an edge. -/
  edge : ∀ {v w : G.Vertex}, G.Edge v w → I → X
  /-- The square between two base paths that a relation connects. -/
  rel : ∀ {v w : G.Vertex}, BasePath G v w → BasePath G v w → I → I → X
  /-- The twist of `pairEta`. -/
  twP : I → I → X → X
  /-- The twist of `fnExt`. -/
  twF : I → I → X → X

variable {S : Families.{u} G}

/-- The types whose loops are twisted. -/
def isLoop : {k : Kind} → Exp S k → Bool
  | _, .id .base _ _ => true
  | _, _ => false

/-- The type is the base type. -/
def isBase : {k : Kind} → Exp S k → Bool
  | _, .base => true
  | _, _ => false

/-- Twist a path between base paths, at the time `r`. -/
noncomputable def V.twist (tw : I → I → X → X) (c : Bool) (r : I) (y : V X) : V X :=
  if c then .path .dots fun s => .dot (tw r s (y.at s).pt) else y

/-- What an expression means, as a type and as a term.  Only one of the two matters. -/
abbrev Sem (X : Type w) [Inhabited X] := STy X × STm X

/-- The meaning of an expression at another environment. -/
def Sem.pull (m : Sem X) (f : Env X → Env X) : Sem X := (m.1.pull f, fun ρ => m.2 (f ρ))

/-- A term has no meaning as a type. -/
def Sem.tm (a : STm X) : Sem X := (.fam, a)

/-- A type has no meaning as a term. -/
def Sem.ty (A : STy X) : Sem X := (A, fun _ => .star)

open Classical in
/-- The meaning of `lam`. -/
noncomputable def sLam (A B : STy X) (b : STm X) : STm X := fun ρ =>
  .fn A.sh B.sh fun x => if A.Mem ρ x then b (cons x ρ) else .dflt B.sh

/-- The meaning of `fnExt`. -/
noncomputable def sFnExt (tw : I → I → X → X) (c : Bool) (A B : STy X) (h : STm X) : STm X :=
  fun ρ => .path (.fn A.sh B.sh) fun r =>
    sLam A B (fun ρ' => .twist tw c r (((h (tl ρ')).app (ρ' 0)).at r)) ρ

/-- The meaning of `pairEta`. -/
noncomputable def sPairEta (tw : I → I → X → X) (c : Bool) (A B : STy X) (s : STm X) : STm X :=
  fun ρ => .path (.pair A.sh B.sh) fun r =>
    let y := (sObsBeta (A.sig B) B (fun ρ => (ρ 1).pair (ρ 0)) s ρ).at r
    if c then (V.twist tw c r y.fst).pair y.snd else y

/-- The meaning of `triangle`. -/
noncomputable def sTriangle (Y B : STy X) (h s : STm X) : STm X := fun ρ =>
  .unmap Y ρ (sObsBeta Y B h s ρ).at

/-- **The interpretation.** -/
noncomputable def eval (M : Interp G X) : {k : Kind} → Exp S k → Sem X
  | _, .base => .ty (.base M.space)
  | _, .fam _ _ => .ty .fam
  | _, .sig A B => .ty ((eval M A).1.sig (eval M B).1)
  | _, .id A a b => .ty ((eval M A).1.id (eval M a).2 (eval M b).2)
  | _, .pi A B => .ty ((eval M A).1.pi (eval M B).1)
  | _, .univ => .ty .fam
  | _, .el _ => .ty .fam
  | _, .var i => .tm fun ρ => ρ i
  | _, .vertex v => .tm fun _ => .dot (M.vertex v)
  | _, .point _ => .tm fun _ => .star
  | _, .edge e => .tm fun _ => .path .dots fun s => .dot (M.edge e s)
  | _, .rel p q => .tm fun _ =>
      .path (.path .dots) fun r => .path .dots fun s => .dot (M.rel p q r s)
  | _, .over _ _ _ => .tm fun _ => V.star.refl
  | _, .refl a => .tm (sRefl (eval M a).2)
  | _, .pair _ a b => .tm fun ρ => ((eval M a).2 ρ).pair ((eval M b).2 ρ)
  | _, .fst s => .tm fun ρ => ((eval M s).2 ρ).fst
  | _, .snd s => .tm fun ρ => ((eval M s).2 ρ).snd
  | _, .J C _ d _ p => .tm (sJ (eval M C).1 (eval M d).2 (eval M p).2)
  | _, .fstBeta _ a _ => .tm (sRefl (eval M a).2)
  | _, .sndBeta B a b => .tm (sJBeta ((eval M B).1.pull tl) (eval M a).2 (eval M b).2)
  | _, .pairEta A B s => .tm (sPairEta M.twP (isLoop A && isBase B) (eval M A).1 (eval M B).1
      (eval M s).2)
  | _, .jBeta C a d => .tm (sJBeta (eval M C).1 (eval M a).2 (eval M d).2)
  | _, .fnExtRefl _ _ f => .tm (sRefl (sRefl (eval M f).2))
  | _, .triangle _ Y B h s => .tm (sTriangle (eval M Y).1 (eval M B).1 (eval M h).2 (eval M s).2)
  | _, .lam A B b => .tm (sLam (eval M A).1 (eval M B).1 (eval M b).2)
  | _, .app f a => .tm fun ρ => ((eval M f).2 ρ).app ((eval M a).2 ρ)
  | _, .lamBeta b a => .tm (sRefl fun ρ => (eval M b).2 (cons ((eval M a).2 ρ) ρ))
  | _, .fnExt A B _ _ h => .tm (sFnExt M.twF (isLoop B) (eval M A).1 (eval M B).1 (eval M h).2)
  | _, .fnExtBeta _ B _ _ h a => .tm fun ρ =>
      .unmap (eval M B).1 (cons ((eval M a).2 ρ) ρ) (((eval M h).2 ρ).app ((eval M a).2 ρ)).at
  | _, .fnExtEta _ _ _ _ _ => .tm fun _ => .star
  | _, .fnExtTriangle _ _ _ _ _ _ => .tm fun _ => .star
  | _, .fnExtReflTriangle _ _ _ _ => .tm fun _ => .star
  | _, .code _ => .tm fun _ => .star
  | _, .pack _ _ => .tm fun _ => .star
  | _, .unpack _ _ => .tm fun _ => .star
  | _, .unpackPack _ _ => .tm fun _ => .star
  | _, .packUnpack _ _ => .tm fun _ => .star
  | _, .codeTriangle _ _ => .tm fun _ => .star
  | _, .ua _ _ _ _ _ _ => .tm fun _ => .star
  | _, .uaBeta _ _ _ _ _ _ _ => .tm fun _ => .star
  | _, .isSet _ _ => .tm fun _ => .star
  | _, .nat => .ty .fam
  | _, .zero => .tm fun _ => .star
  | _, .succ _ => .tm fun _ => .star
  | _, .natRec _ _ _ _ => .tm fun _ => .star
  | _, .zeroBeta _ _ _ => .tm fun _ => .star
  | _, .succBeta _ _ _ _ => .tm fun _ => .star
  | _, .split _ _ _ c s => .tm fun ρ =>
      (eval M c).2 (cons ((eval M s).2 ρ).snd (cons ((eval M s).2 ρ).fst ρ))
  | _, .splitBeta _ _ _ c a b => .tm (sRefl fun ρ =>
      (eval M c).2 (cons ((eval M b).2 ρ) (cons ((eval M a).2 ρ) ρ)))

variable (M : Interp G X)

/-! ## Renaming and substitution -/

omit [Inhabited X] in
theorem lft_ren (r : Nat → Nat) :
    (fun ρ : Env X => fun i => ρ (liftRen r i)) = lft fun ρ i => ρ (r i) := by
  funext ρ i; cases i <;> rfl

@[simp] theorem isLoop_ren {k : Kind} (t : Exp S k) (r : Nat → Nat) :
    isLoop (t.ren r) = isLoop t := by
  cases t with
  | id A => cases A <;> rfl
  | _ => rfl

@[simp] theorem isBase_ren {k : Kind} (t : Exp S k) (r : Nat → Nat) :
    isBase (t.ren r) = isBase t := by cases t <;> rfl

section Pull

variable (f : Env X → Env X) (A B C Y : STy X) (a a' b d h p q s z u : STm X)

theorem sJ_pull : sJ (C.pull (lft (lft f))) (fun ρ => d (f ρ)) (fun ρ => p (f ρ)) =
    fun ρ => sJ C d p (f ρ) := rfl

theorem sTransport_pull : sTransport (B.pull (lft f)) (fun ρ => p (f ρ)) (fun ρ => a (f ρ)) =
    fun ρ => sTransport B p a (f ρ) := rfl

theorem sSymm_pull : sSymm (A.pull f) (fun ρ => a (f ρ)) (fun ρ => p (f ρ)) =
    fun ρ => sSymm A a p (f ρ) := rfl

theorem sTrans_pull : sTrans (A.pull f) (fun ρ => a (f ρ)) (fun ρ => p (f ρ))
    (fun ρ => q (f ρ)) = fun ρ => sTrans A a p q (f ρ) := rfl

theorem sMap_pull : sMap (Y.pull f) (fun ρ => u (lft (lft f) ρ)) (fun ρ => a (f ρ))
    (fun ρ => p (f ρ)) = fun ρ => sMap Y u a p (f ρ) := rfl

theorem sJBeta_pull : sJBeta (C.pull (lft (lft f))) (fun ρ => a (f ρ)) (fun ρ => d (f ρ)) =
    fun ρ => sJBeta C a d (f ρ) := rfl

theorem sOnSnd_pull : sOnSnd (fun ρ => h (lft (lft f) ρ)) (fun ρ => a (f ρ)) =
    fun ρ => sOnSnd h a (lft (lft f) ρ) := rfl

theorem sOnFst_pull : sOnFst (B.pull (lft f)) (fun ρ => h (lft (lft f) ρ)) (fun ρ => z (f ρ)) =
    fun ρ => sOnFst B h z (lft (lft f) ρ) := rfl

theorem sMap₂_pull : sMap₂ (Y.pull f) (B.pull (lft f)) (fun ρ => h (lft (lft f) ρ))
    (fun ρ => a (f ρ)) (fun ρ => a' (f ρ)) (fun ρ => p (f ρ)) (fun ρ => z (f ρ))
    (fun ρ => q (f ρ)) = fun ρ => sMap₂ Y B h a a' p z q (f ρ) := by
  have e₀ := sTransport_pull f B (p := sRefl a) (a := z)
  have e₁ := sTransport_pull f B (p := p) (a := z)
  have e₂ : sJBeta ((B.pull (lft f)).pull tl) (fun ρ => a (f ρ)) (fun ρ => z (f ρ)) =
    fun ρ => sJBeta (B.pull tl) a z (f ρ) := sJBeta_pull f (B.pull tl) a z
  have m₁ := sMap_pull f Y (u := sOnSnd h a) (a := sTransport B (sRefl a) z)
    (p := sJBeta (B.pull tl) a z)
  have m₂ := sMap_pull f Y (u := sOnFst B h z) (a := a) (p := p)
  have m₃ := sMap_pull f Y (u := sOnSnd h a') (a := sTransport B p z) (p := q)
  have k₁ := sSymm_pull f Y (fun ρ => h (at₂ a (sTransport B (sRefl a) z) ρ))
    (sMap Y (sOnSnd h a) (sTransport B (sRefl a) z) (sJBeta (B.pull tl) a z))
  have k₂ := sTrans_pull f Y (fun ρ => h (at₂ a (sTransport B (sRefl a) z) ρ))
    (sMap Y (sOnFst B h z) a p) (sMap Y (sOnSnd h a') (sTransport B p z) q)
  have k₃ := sTrans_pull f Y (fun ρ => h (at₂ a z ρ))
    (sSymm Y (fun ρ => h (at₂ a (sTransport B (sRefl a) z) ρ))
      (sMap Y (sOnSnd h a) (sTransport B (sRefl a) z) (sJBeta (B.pull tl) a z)))
    (sTrans Y (fun ρ => h (at₂ a (sTransport B (sRefl a) z) ρ))
      (sMap Y (sOnFst B h z) a p) (sMap Y (sOnSnd h a') (sTransport B p z) q))
  refine Eq.trans ?_ k₃
  rw [← k₁, ← k₂, ← m₁, ← m₂, ← m₃, ← e₀, ← e₁, ← e₂]
  rfl

theorem sObsBeta_pull : sObsBeta (Y.pull f) (B.pull (lft f)) (fun ρ => h (lft (lft f) ρ))
    (fun ρ => s (f ρ)) = fun ρ => sObsBeta Y B h s (f ρ) := by
  have e := sJBeta_pull f (B.pull tl) (fun ρ => (s ρ).fst) fun ρ => (s ρ).snd
  refine Eq.trans ?_ (sMap₂_pull f B Y (fun ρ => (s ρ).fst) (fun ρ => (s ρ).fst) h
    (sRefl fun ρ => (s ρ).fst) (sJBeta (B.pull tl) (fun ρ => (s ρ).fst) fun ρ => (s ρ).snd)
    fun ρ => (s ρ).snd)
  rw [← e]
  rfl

theorem sLam_pull : sLam (A.pull f) (B.pull (lft f)) (fun ρ => b (lft f ρ)) =
    fun ρ => sLam A B b (f ρ) := rfl

variable (tw : I → I → X → X) (c : Bool)

theorem sFnExt_pull : sFnExt tw c (A.pull f) (B.pull (lft f)) (fun ρ => h (f ρ)) =
    fun ρ => sFnExt tw c A B h (f ρ) := rfl

theorem sPairEta_pull : sPairEta tw c (A.pull f) (B.pull (lft f)) (fun ρ => s (f ρ)) =
    fun ρ => sPairEta tw c A B s (f ρ) := by
  have e : sObsBeta ((A.pull f).sig (B.pull (lft f))) (B.pull (lft f))
      (fun ρ => (ρ 1).pair (ρ 0)) (fun ρ => s (f ρ)) = fun ρ => sObsBeta (A.sig B) B
        (fun ρ => (ρ 1).pair (ρ 0)) s (f ρ) :=
    sObsBeta_pull f B (A.sig B) (fun ρ => (ρ 1).pair (ρ 0)) s
  unfold sPairEta
  rw [e]
  rfl

theorem sTriangle_pull : sTriangle (Y.pull f) (B.pull (lft f)) (fun ρ => h (lft (lft f) ρ))
    (fun ρ => s (f ρ)) = fun ρ => sTriangle Y B h s (f ρ) := by
  unfold sTriangle
  rw [sObsBeta_pull]; rfl

end Pull

theorem eval_ren {k : Kind} (t : Exp S k) (r : Nat → Nat) :
    eval M (t.ren r) = (eval M t).pull fun ρ i => ρ (r i) := by
  induction t generalizing r with
  | pairEta A B s iA iB is =>
      simp only [Exp.ren, eval, isLoop_ren, isBase_ren, iA, iB, is, lft_ren]
      exact congrArg Sem.tm (sPairEta_pull _ (eval M A).1 (eval M B).1 (eval M s).2 _ _)
  | triangle A Y B h s _ iY iB ih is =>
      simp only [Exp.ren, eval, iY, iB, ih, is, lft_ren]
      exact congrArg Sem.tm (sTriangle_pull _ (eval M B).1 (eval M Y).1 (eval M h).2 (eval M s).2)
  | _ => simp only [Exp.ren, eval, isLoop_ren, *, lft_ren]; rfl

/-- The environment of a substitution. -/
noncomputable def subE (θ : Nat → Tm S) (ρ : Env X) : Env X := fun i => (eval M (θ i)).2 ρ

theorem subE_lift (θ : Nat → Tm S) : subE M (lift θ) = lft (subE M θ) := by
  funext ρ i
  cases i with
  | zero => rfl
  | succ i => exact congrFun (congrArg Prod.snd (eval_ren M (θ i) Nat.succ)) ρ

@[simp] theorem isBase_subst (t : Ty S) (θ : Nat → Tm S) : isBase (t.subst θ) = isBase t := by
  cases t <;> rfl

@[simp] theorem isLoop_subst (t : Ty S) (θ : Nat → Tm S) : isLoop (t.subst θ) = isLoop t := by
  cases t with
  | id A => cases A <;> rfl
  | _ => rfl

theorem eval_tm (t : Tm S) : (eval M t).1 = .fam := by cases t <;> rfl

/-- **Substitution is change of environment.** -/
theorem eval_subst {k : Kind} (t : Exp S k) (θ : Nat → Tm S) :
    eval M (t.subst θ) = (eval M t).pull (subE M θ) := by
  induction t generalizing θ with
  | var i => exact Prod.ext (eval_tm M _) rfl
  | pairEta A B s iA iB is =>
      simp only [Exp.subst, eval, isLoop_subst, isBase_subst, iA, iB, is, subE_lift]
      exact congrArg Sem.tm (sPairEta_pull _ (eval M A).1 (eval M B).1 (eval M s).2 _ _)
  | triangle A Y B h s _ iY iB ih is =>
      simp only [Exp.subst, eval, iY, iB, ih, is, subE_lift]
      exact congrArg Sem.tm (sTriangle_pull _ (eval M B).1 (eval M Y).1 (eval M h).2 (eval M s).2)
  | _ => simp only [Exp.subst, eval, isLoop_subst, *, subE_lift]; rfl

end Plot

end ComputationalPaths.DependentPath
