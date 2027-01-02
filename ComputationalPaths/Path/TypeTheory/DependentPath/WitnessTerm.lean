/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitTerms
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessMove

/-!
# The witness of a term

One recursion over the raw syntax gives every type and every term a meaning in every world
`Δ`, for given terms `σ` and witnesses `w` of the variables.

* `sem`: the meaning.  A term `t` gets a witness, `wit t Δ σ w`.  A type `A` gets a property
  `Fits A Δ σ w` of a point and a witness of it, that the witness is *the right one*.
* For the base every witness is right.  A point of a family has to come from a given point
  (`Reached`), unless the calculus is `Collapsed`.  A path from `a` to `b` has to move the witness
  of `a` to that of `b`.  A function has to have right values at the right witnesses, and no other
  values.  The witness of a point `a` of the universe says which elements of `el a` are right.
* `sem_subst`: the meaning of `t.subst τ` is the meaning of `t` at the meanings of `τ`, if
  these commute with maps of worlds (`Natural`).

No choice is used: where a witness is one with some property, there is only one, and `W.desc` gives
it.

The witness of an abstraction, a pair or a path induction moves the given witnesses back
along the beta step, so that this step respects witnesses.
-/

-- Lean 4.37's sparse matcher depends on choice through core bitwise arithmetic.
-- Use ordinary constructor splitting to retain constructive axiom dependencies.
set_option backward.match.sparseCases false

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' Δ'' : LiveWorld S R}

/-- Substitute `ρ` in the terms of `σ`. -/
abbrev thenSub (σ τ : Nat → Tm S) : Nat → Tm S := fun i => (σ i).subst τ

/-- Restrict all witnesses of `w`. -/
abbrev resAll (w : Nat → W Δ) (θ : Hom Δ' Δ) : Nat → W Δ' := fun i => (w i).res θ

/-- The point `t` of `F` over `a` is connected to the transport of a given point. -/
def Reached (Δ : LiveWorld S R) (F : S.Sym) (a t : Tm S) : Prop :=
  ∃ (v : G.Vertex) (x : S.Pt F v) (p : Tm S), Δ.Has p (.id .base (.vertex v) a) ∧
    Connected R Δ.ctx (.fam F a) (Tm.transport (.fam F (.var 0)) (.vertex v) a p (.point x)) t

/-- The value of the function `z` at the witness `x` of `a`. -/
def W.ap (z : W Δ) (a : Tm S) (x : W Δ) : W Δ :=
  match z with
  | ⟨.fn _ t, φ⟩ => .desc t (Rel ⟨_, φ⟩ (.id Δ.toWorld) a x)
  | _ => .star

/-- Witnesses of `J C a d b p` from those of `d`: back along `jBeta`, then along `p`. -/
def witJ (Δ : LiveWorld S R) (C : Ty S) (a d b p : Tm S) (x : W Δ) : W Δ :=
  tr Δ (jOver C a d) a b p (bwd Δ (.J C a d a (.refl a)) d (.jBeta C a d) x)

/-- Witnesses of `snd (a, b)` from those of `b`: back along `sndBeta`, back along the
transport over `fstBeta`, and then along the computation of transport. -/
def witSnd (Δ : LiveWorld S R) (B : Ty S) (a b : Tm S) (y : W Δ) : W Δ :=
  let f := Exp.fst (.pair B a b)
  let z := Exp.snd (.pair B a b)
  fwd Δ (.J B.wk f z f (.refl f)) z (.jBeta B.wk f z) (trI Δ (jOver B.wk f z) f a (.fstBeta B a b)
    (bwd Δ (.J B.wk f z a (.fstBeta B a b)) b (.sndBeta B a b) y))

/-- Witnesses of `(a, b)` from those of `a` and `b`. -/
def witPair (Δ : LiveWorld S R) (B : Ty S) (a b : Tm S) (x y : W Δ) : W Δ :=
  .pair (bwd Δ (.fst (.pair B a b)) a (.fstBeta B a b) x) (witSnd Δ B a b y)

/-- Witnesses of `split A B C c s` from those of `c` at the projections of `s`: along the eta step,
which gives those of the derived rule, and back along the path between the two rules. -/
def witSplit (Δ : LiveWorld S R) (A B C : Ty S) (c s : Tm S) (x : W Δ) : W Δ :=
  bwd Δ (.split A B C c s) (Tm.splitVal A B C c s) (Tm.splitPath A B C c s)
    (witJ Δ C.wk (Tm.eta B s) (Tm.at₂ c (.fst s) (.snd s)) s (.pairEta A B s) x)

/-- The recursion with the data `C`, `z` and `s`, at the variable of a new number. -/
def recFn (C : Ty S) (z s : Tm S) : Tm S :=
  .natRec (C.ren (liftRen Nat.succ)) z.wk (s.ren (liftRen (liftRen Nat.succ))) (.var 0)

/-- Witnesses of `natRec C z s k` for the numerals `k`, from the witness `x` of `z` and the function
`f` that gives those of `s`.  They move back along the computation rules. -/
def recNum (Δ : LiveWorld S R) (C : Ty S) (z s : Tm S) (x : W Δ)
    (f : Nat → W Δ → W Δ) : Nat → W Δ
  | 0 => bwd Δ (.natRec C z s .zero) z (.zeroBeta C z s) x
  | k + 1 => bwd Δ (.natRec C z s (.succ (numeral S k)))
      (s.subst (inst₂ (numeral S k) (.natRec C z s (numeral S k))))
      (.succBeta C z s (numeral S k)) (f k (recNum Δ C z s x f k))

open Classical in
/-- A path from the numeral `k` to `n`, if there is one.  Its choice is not needed for the witnesses
of a recursion, since all such paths move them in the same way. -/
noncomputable def toNumber (Δ : LiveWorld S R) (k : Nat) (n : Tm S) : Tm S :=
  if H : ∃ p, Δ.Has p (.id .nat (numeral S k) n) then H.choose else .zero

/-- Witnesses of `natRec C z s n` from the witness of `n`: those for its numeral, moved along any
path from the numeral to `n`. -/
def witRec (Δ : LiveWorld S R) (C : Ty S) (z s n : Tm S) (x : W Δ) (f : Nat → W Δ → W Δ)
    (v : W Δ) : W Δ :=
  .desc (form C) fun y => ∃ k, v = .num k ∧ ∃ p, Δ.Has p (.id .nat (numeral S k) n) ∧
    Moves Δ (recFn C z s).wk (numeral S k) n p (recNum Δ C z s x f k) y

/-- A function that is given by the pairs of an argument and its value. -/
def W.fn (s t : Form) (P : ∀ Δ' : LiveWorld S R, Hom Δ' Δ → Tm S → W Δ' → W Δ' → Prop) : W Δ :=
  ⟨.fn s t, fun Δ' ρ c x y => P Δ' ρ c ⟨s, x⟩ ⟨t, y⟩⟩

/-- The witness of the form `s` for `t` that has the property `P`, if there is exactly one. -/
def W.right (s : Form) (P : Tm S → W Δ → Prop) (t : Tm S) : W Δ :=
  .desc s fun x => Is s t x ∧ P t x

/-- What the gluing gives for a type and for a term: a property of the witnesses of its points,
and a witness. -/
def Sem (Δ : LiveWorld S R) : Kind → Type u
  | .ty => ULift (Tm S → W Δ → Prop)
  | .tm => W Δ

/-- **The meaning of types and terms.**  A type gives the property that a witness of a point of
the type is the right one.  For an identity type it says that the path moves the witness of
the one end to that of the other.  For a function type it says that the function has right
values, exactly at the right witnesses.  A term gives a witness.  That of `code A` says that
`t` is right if `unpack A t` has a right witness, and `unpack` gives this witness. -/
def sem :
    {k : Kind} → Exp S k → (Δ : LiveWorld S R) → (Nat → Tm S) → (Nat → W Δ) → Sem Δ k
  | _, .base, _, _, _ => ⟨fun _ _ => True⟩
  | _, .fam F a, Δ, σ, _ => ⟨fun t _ => Reached Δ F (a.subst σ) t ∨ Collapsed S R⟩
  | _, .sig A B, Δ, σ, w => ⟨fun t z => (sem A Δ σ w).down (.fst t) z.fst ∧
      (sem B Δ (cons (.fst t) σ) (cons z.fst w)).down (.snd t) z.snd⟩
  | _, .id _ a b, Δ, σ, w => ⟨fun t _ =>
      Moves Δ (.var 1) (a.subst σ) (b.subst σ) t (sem a Δ σ w) (sem b Δ σ w)⟩
  | _, .pi A B, Δ, σ, w => ⟨fun f z =>
      (∀ Δ' (ρ : Hom Δ' Δ) c x, Δ'.Has c (A.subst (thenSub σ ρ.sub)) → Is (form A) c x →
        (sem A Δ' (thenSub σ ρ.sub) (resAll w ρ)).down c x → ∃ y, z.Rel ρ c x y ∧
          (sem B Δ' (cons c (thenSub σ ρ.sub)) (cons x (resAll w ρ))).down
            (.app (f.subst ρ.sub) c) y) ∧
      ∀ Δ' (ρ : Hom Δ' Δ) c x y, z.Rel ρ c x y →
        (sem A Δ' (thenSub σ ρ.sub) (resAll w ρ)).down c x⟩
  | _, .univ, _, _, _ | _, .nat, _, _, _ => ⟨fun _ _ => True⟩
  | _, .el a, Δ, σ, w => ⟨fun t _ => W.El (sem a Δ σ w) (.id Δ.toWorld) t⟩
  | _, .var i, _, _, w => w i
  | _, .vertex v, Δ, _, _ => (⟨.leaf, cls Δ (.vertex v) v (.refl (.vertex v))⟩ : W Δ)
  | _, .pair B a b, Δ, σ, w =>
      witPair Δ (B.subst (lift σ)) (a.subst σ) (b.subst σ) (sem a Δ σ w) (sem b Δ σ w)
  | _, .fst s, Δ, σ, w => W.fst (sem s Δ σ w)
  | _, .snd s, Δ, σ, w => W.snd (sem s Δ σ w)
  | _, .J C a d b p, Δ, σ, w =>
      witJ Δ (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ) (b.subst σ) (p.subst σ) (sem d Δ σ w)
  | _, .lam A B b, Δ, σ, w => (W.fn (form A) (form B) fun Δ' ρ c x y =>
      Δ'.Has c (A.subst (thenSub σ ρ.sub)) ∧ Is (form A) c x ∧
      (sem A Δ' (thenSub σ ρ.sub) (resAll w ρ)).down c x ∧
      Moves Δ' (.var 1) (.app (.lam (A.subst (thenSub σ ρ.sub)) (B.subst (lift (thenSub σ ρ.sub)))
          (b.subst (lift (thenSub σ ρ.sub)))) c) (b.subst (cons c (thenSub σ ρ.sub)))
        (.lamBeta (b.subst (lift (thenSub σ ρ.sub))) c) y
        (sem b Δ' (cons c (thenSub σ ρ.sub)) (cons x (resAll w ρ))) : W Δ)
  | _, .app f a, Δ, σ, w => W.ap (sem f Δ σ w) (a.subst σ) (sem a Δ σ w)
  | _, .code A, Δ, σ, w => (⟨.univ, fun Δ' ρ t =>
      Δ'.Has t (.el (.code (A.subst (thenSub σ ρ.sub)))) ∧
      ∃ x, Is (form A) (.unpack (A.subst (thenSub σ ρ.sub)) t) x ∧
        (sem A Δ' (thenSub σ ρ.sub) (resAll w ρ)).down
          (.unpack (A.subst (thenSub σ ρ.sub)) t) x⟩ : W Δ)
  | _, .unpack A x, Δ, σ, w => W.right (form A) (sem A Δ σ w).down (.unpack (A.subst σ) (x.subst σ))
  | _, .zero, Δ, _, _ => (.num 0 : W Δ)
  | _, .succ n, Δ, σ, w => W.succ (sem n Δ σ w)
  | _, .natRec C z s n, Δ, σ, w =>
      let C' := C.subst (lift σ)
      let z' := z.subst σ
      let s' := s.subst (lift (lift σ))
      witRec Δ C' z' s' (n.subst σ) (sem z Δ σ w)
        (fun k v => sem s Δ (cons (.natRec C' z' s' (numeral S k)) (cons (numeral S k) σ))
          (cons v (cons (.num k) w))) (sem n Δ σ w)
  | _, .split A B C c s, Δ, σ, w =>
      witSplit Δ (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ)) (c.subst (lift (lift σ)))
        (s.subst σ) (sem c Δ (cons (.snd (s.subst σ)) (cons (.fst (s.subst σ)) σ))
          (cons (W.snd (sem s Δ σ w)) (cons (W.fst (sem s Δ σ w)) w)))
  | _, .point _, Δ, _, _ | _, .edge _, Δ, _, _ | _, .rel _ _, Δ, _, _
  | _, .over _ _ _, Δ, _, _ | _, .refl _, Δ, _, _ | _, .fstBeta _ _ _, Δ, _, _
  | _, .sndBeta _ _ _, Δ, _, _ | _, .pairEta _ _ _, Δ, _, _ | _, .jBeta _ _ _, Δ, _, _
  | _, .triangle _ _ _ _ _, Δ, _, _ | _, .lamBeta _ _, Δ, _, _ | _, .fnExt _ _ _ _ _, Δ, _, _
  | _, .fnExtBeta _ _ _ _ _ _, Δ, _, _ | _, .fnExtRefl _ _ _, Δ, _, _
  | _, .fnExtEta _ _ _ _ _, Δ, _, _ | _, .fnExtReflTriangle _ _ _ _, Δ, _, _
  | _, .fnExtTriangle _ _ _ _ _ _, Δ, _, _ | _, .pack _ _, Δ, _, _
  | _, .unpackPack _ _, Δ, _, _ | _, .packUnpack _ _, Δ, _, _
  | _, .codeTriangle _ _, Δ, _, _
  | _, .ua _ _ _ _ _ _, Δ, _, _ | _, .uaBeta _ _ _ _ _ _ _, Δ, _, _
  | _, .zeroBeta _ _ _, Δ, _, _ | _, .succBeta _ _ _ _, Δ, _, _
  | _, .isSet _ _, Δ, _, _ | _, .splitBeta _ _ _ _ _ _, Δ, _, _ => (W.star : W Δ)

/-- The witness of a term. -/
abbrev wit (t : Tm S) (Δ : LiveWorld S R) (σ : Nat → Tm S) (w : Nat → W Δ) : W Δ :=
  sem t Δ σ w

/-- The witness `x` of `t : A[σ]` is the right one. -/
abbrev Fits (A : Ty S) (Δ : LiveWorld S R) (σ : Nat → Tm S) (w : Nat → W Δ) (t : Tm S) (x : W Δ) :
    Prop := (sem A Δ σ w).down t x

/-! ## Substitution -/

theorem resAll_cons (x : W Δ) (w : Nat → W Δ) (θ : Hom Δ' Δ) :
    resAll (cons x w) θ = cons (x.res θ) (resAll w θ) := by
  funext i; cases i <;> rfl

theorem thenSub_cons (a : Tm S) (σ τ : Nat → Tm S) :
    thenSub (cons a σ) τ = cons (a.subst τ) (thenSub σ τ) := by
  funext i; cases i <;> rfl

theorem thenSub_comp (σ : Nat → Tm S) (θ : Hom Δ' Δ) (ρ : Hom Δ'' Δ') :
    thenSub (thenSub σ θ.sub) ρ.sub = thenSub σ (θ.comp ρ).sub :=
  funext fun _ => Exp.subst_subst _ _ _

theorem resAll_comp (w : Nat → W Δ) (θ : Hom Δ' Δ) (ρ : Hom Δ'' Δ') :
    resAll (resAll w θ) ρ = resAll w (θ.comp ρ) := funext fun _ => W.res_res _ _ _

private theorem cons_liftRen {X : Type u} (x : X) (f : Nat → X) (r : Nat → Nat) :
    (fun i => cons x f (liftRen r i)) = cons x fun i => f (r i) := by
  funext i; cases i <;> rfl

/-- The meaning of a renamed term. -/
theorem sem_ren {k : Kind} (t : Exp S k) : ∀ (r : Nat → Nat) (Δ : LiveWorld S R) (σ : Nat → Tm S)
    (w : Nat → W Δ), sem (t.ren r) Δ σ w = sem t Δ (fun i => σ (r i)) fun i => w (r i) := by
  induction t <;> intro r Δ σ w <;>
    simp_all only [Exp.ren, sem, Exp.subst_ren, Exp.lift_ren, cons_liftRen, form_ren] <;> rfl

theorem sem_wk {k : Kind} (t : Exp S k) (a : Tm S) (x : W Δ) (σ : Nat → Tm S) (w : Nat → W Δ) :
    sem t.wk Δ (cons a σ) (cons x w) = sem t Δ σ w := sem_ren t _ _ _ _

/-- The witness of `t` commutes with maps of worlds. -/
def Natural (t : Tm S) (Δ : LiveWorld S R) (σ : Nat → Tm S) (w : Nat → W Δ) : Prop :=
  ∀ {Δ' : LiveWorld S R} (θ : Hom Δ' Δ),
    wit t Δ' (thenSub σ θ.sub) (resAll w θ) = (wit t Δ σ w).res θ

theorem Natural.res {t : Tm S} {σ : Nat → Tm S} {w : Nat → W Δ} (h : Natural t Δ σ w)
    (θ : Hom Δ' Δ) : Natural t Δ' (thenSub σ θ.sub) (resAll w θ) := fun ρ => by
  rw [thenSub_comp, resAll_comp, h, h, W.res_res]

theorem Natural.lift {τ σ : Nat → Tm S} {w : Nat → W Δ} (h : ∀ i, Natural (τ i) Δ σ w) (c : Tm S)
    (x : W Δ) (i : Nat) : Natural (lift τ i) Δ (cons c σ) (cons x w) := fun θ => by
  rw [thenSub_cons, resAll_cons]
  cases i with
  | zero => rfl
  | succ i => exact (sem_wk _ _ _ _ _).trans ((h i θ).trans (congrArg _ (sem_wk _ _ _ _ _).symm))

/-- **The meaning of a term after substitution**, if the witnesses of the new terms commute with
maps of worlds. -/
theorem sem_subst {k : Kind} (t : Exp S k) : ∀ {τ : Nat → Tm S} {Δ : LiveWorld S R} {σ : Nat → Tm S}
    {w : Nat → W Δ}, (∀ i, Natural (τ i) Δ σ w) →
      sem (t.subst τ) Δ σ w = sem t Δ (thenSub τ σ) fun i => wit (τ i) Δ σ w := by
  have e₁ : ∀ (τ σ : Nat → Tm S) (c : Tm S),
      thenSub (lift τ) (cons c σ) = cons c (thenSub τ σ) := fun τ σ c => by
    funext i; cases i with
    | zero => rfl
    | succ i => exact Exp.subst_ren _ _ _
  have e₂ : ∀ {Δ : LiveWorld S R} (τ σ : Nat → Tm S) (w : Nat → W Δ) (c : Tm S) (x : W Δ),
      (fun i => wit (lift τ i) Δ (cons c σ) (cons x w)) = cons x fun i => wit (τ i) Δ σ w :=
    fun τ σ w c x => by
      funext i; cases i with
      | zero => rfl
      | succ i => exact sem_wk _ _ _ _ _
  have e₃ : ∀ {Δ Δ' : LiveWorld S R} (τ σ : Nat → Tm S) (w : Nat → W Δ) (ρ : Hom Δ' Δ),
      (∀ i, Natural (τ i) Δ σ w) → (fun i => wit (τ i) Δ' (thenSub σ ρ.sub) (resAll w ρ)) =
        resAll (fun i => wit (τ i) Δ σ w) ρ := fun τ σ w ρ h => funext fun i => h i ρ
  have e₄ : ∀ (τ σ ρ : Nat → Tm S), thenSub τ (thenSub σ ρ) = thenSub (thenSub τ σ) ρ :=
    fun τ σ ρ => funext fun i => (Exp.subst_subst _ _ _).symm
  have e₅ : ∀ (τ σ : Nat → Tm S), (fun i => (lift τ i).subst (lift σ)) = lift (thenSub τ σ) :=
    Exp.lift_subst
  induction t with
  | sig A B iA iB =>
      intro τ Δ σ w h
      simp only [Exp.subst, sem, iA h, iB (Natural.lift h _ _), e₁, e₂]
      rfl
  | pi A B iA iB =>
      intro τ Δ σ w h
      have iA' := fun {Δ'} (ρ : Hom Δ' Δ) => iA fun i => Natural.res (h i) ρ
      have iB' := fun {Δ'} (ρ : Hom Δ' Δ) c x =>
        iB (Natural.lift (fun i => Natural.res (h i) ρ) c x)
      simp only [e₁, e₂, e₃ _ _ _ _ h, e₄] at iA' iB'
      simp only [Exp.subst, sem, iA', iB', form_subst, Exp.subst_subst A]
      simp only [← e₄]; rfl
  | lam A B b iA iB ib =>
      intro τ Δ σ w h
      have iA' := fun {Δ'} (ρ : Hom Δ' Δ) => iA fun i => Natural.res (h i) ρ
      have ib' := fun {Δ'} (ρ : Hom Δ' Δ) c x =>
        ib (Natural.lift (fun i => Natural.res (h i) ρ) c x)
      simp only [e₁, e₂, e₃ _ _ _ _ h, e₄] at iA' ib'
      simp only [Exp.subst, sem, form_subst, iA', ib', Exp.subst_subst A, Exp.subst_subst B,
        Exp.subst_subst b, e₅]
      have e₆ : ∀ (τ σ : Nat → Tm S) (c : Tm S),
        (fun i => (lift τ i).subst (cons c σ)) = cons c (thenSub τ σ) := e₁
      simp only [← e₄, e₆]; rfl
  | id A a b _ ia ib =>
      intro τ Δ σ w h
      simp only [Exp.subst, sem, ia h, ib h, Exp.subst_subst]; rfl
  | pair B a b _ ia ib =>
      intro τ Δ σ w h
      simp only [Exp.subst, sem, ia h, ib h, Exp.subst_subst, e₅]; rfl
  | fst s ih | snd s ih => intro τ Δ σ w h; simp only [Exp.subst, sem, ih h]; rfl
  | J C a d b p _ _ id _ _ =>
      intro τ Δ σ w h
      have e₇ : ∀ (τ σ : Nat → Tm S), thenSub (lift τ) (lift σ) = lift (thenSub τ σ) := e₅
      simp only [Exp.subst, sem, id h, Exp.subst_subst, e₅, e₇]; rfl
  | app f a ih ia => intro τ Δ σ w h; simp only [Exp.subst, sem, ih h, ia h, Exp.subst_subst]; rfl
  | fam F a => intro τ Δ σ w h; simp only [Exp.subst, sem, Exp.subst_subst]; rfl
  | el a ih => intro τ Δ σ w h; simp only [Exp.subst, sem, ih h]; rfl
  | code A iA =>
      intro τ Δ σ w h
      have iA' := fun {Δ'} (ρ : Hom Δ' Δ) => iA fun i => Natural.res (h i) ρ
      simp only [e₃ _ _ _ _ h, e₄] at iA'
      simp only [Exp.subst, sem, iA', form_subst, Exp.subst_subst A]
      simp only [← e₄]; rfl
  | succ n ih => intro τ Δ σ w h; simp only [Exp.subst, sem, ih h]; rfl
  | natRec C z s n _ iz is i =>
      intro τ Δ σ w h
      have is' := fun (c c' : Tm S) (x x' : W Δ) =>
        is (Natural.lift (Natural.lift h c x) c' x')
      simp only [e₁, e₂] at is'
      have e₇ : ∀ (τ σ : Nat → Tm S), thenSub (lift τ) (lift σ) = lift (thenSub τ σ) := e₅
      simp only [Exp.subst, sem, iz h, i h, is', Exp.subst_subst, e₅, e₇]; rfl
  | split A B C c s _ _ _ ic is =>
      intro τ Δ σ w h
      have ic' := fun (a a' : Tm S) (x x' : W Δ) =>
        ic (Natural.lift (Natural.lift h a x) a' x')
      simp only [e₁, e₂] at ic'
      have e₇ : ∀ (τ σ : Nat → Tm S), thenSub (lift τ) (lift σ) = lift (thenSub τ σ) := e₅
      simp only [Exp.subst, sem, is h, ic', Exp.subst_subst, e₅, e₇]; rfl
  | unpack A x iA _ =>
      intro τ Δ σ w h; simp only [Exp.subst, sem, iA h, form_subst, Exp.subst_subst]; rfl
  | _ => intros; rfl

end ComputationalPaths.DependentPath
