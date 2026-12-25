/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Substitution

/-!
# Coherence of computations

`PathEq.coherence`: any two computations between the same points are equal, in
every context and at every type.  A computation is a path term built from beta
and eta steps, with no edge.

This used to be a rule of the calculus.  It now follows from finitely many rule
schemas.  Two of them are there only for this purpose, `pair_triangle` and
`lam_triangle`; the rest are the groupoid laws, congruence, functoriality of the
term formers, and naturality of beta and eta.  On the way we derive the
other two triangles, `PathEq.fst_triangle` and `PathEq.snd_triangle` for
products and `PathEq.app_triangle` for functions.  That one triangle law of an
invertible unit and counit gives the other is a standard fact.

## The proof

The proof is normalisation by evaluation, as a logical relation that keeps paths.
We work with `Hom a b`, path terms up to `PathEq`.

* A *value* over a term `t` of base type is a term `n` with a class of paths from
  `t` to `n` (`NF`).  A value at a product is a value of each projection.  A
  value at a function type sends values of an argument, in any larger context,
  to values of the application, naturally in paths and renamings (`Val.Arr`).
* `Val.quote` reads a term and a path off a value, and `Val.reflect` makes a
  value from a path.  Eta steps enter in `quote`.
* `fund` gives every point term a value over each of its substitution instances.
  Beta steps enter at abstractions.
* `fund_comp`: if `p` is a computation from `a` to `b`, then the value of `a` is
  the value of `b` moved back along `p`.  The triangles are used here, for the
  beta and eta steps.
* Quoting gives `p ⬝ c = p' ⬝ c` for two computations `p`, `p'` and one path `c`.
  Cancel `c`.

The other route is Newman's lemma for 2-cells: show termination of beta-eta
reduction, fill every local overlap, and conclude.  We did not take it.  It needs
a termination proof with eta included, it needs all overlaps of steps on typed
de Bruijn terms, and it needs a way from zigzags to reductions.  The logical
relation is a structural recursion on types and terms and needs none of these.
The word "normalisation" is loose for the same reason: the term that `quote`
returns is not shown to be a normal form, since the proof does not need that.

## Earlier work

The statement is not new in kind.

* **Fiore and Saville**, *Coherence for bicategorical cartesian closed structure*
  (Math. Struct. Comput. Sci., 2021).  In the free cartesian closed bicategory on
  any graph, any two parallel 2-cells are equal (Theorem 5.11).  Coherence for
  beta and eta 2-cells is therefore their theorem.  They credit the conjecture to
  Ouaknine's thesis (McGill, 1997), and say that their main results first
  appeared in a conference paper (LICS 2020); we have read neither of these.
  Saville's thesis *Cartesian closed bicategories: type theory and coherence*
  (arXiv 2007.00624) proves the case of a graph with no edges, a set of objects,
  by a Yoneda argument (Theorem 8.5.2) and by normalisation by evaluation
  (Theorem 8.4.6).  The second proof is the model for the route taken here.  We
  have read parts of the paper and of the thesis, not every proof.

  Their products and exponentials are given by universal arrows.  Section 5.2.1
  of the paper names the alternative that is used here: a unit and a counit for
  each, with naturality, invertibility, congruence and the triangle laws.  It
  cites Hilken (1996) and Ouaknine for this.  We state one triangle for products
  and one for functions, and derive the others.

  Other differences: composition there is associative and unital only up to
  isomorphism, so their 2-cells include associators and unitors, while
  substitution here is strict; there is a terminal object there and no unit type
  here; and an edge of their graph is a 1-cell, while an edge here is a path
  between two vertices.  Coherence here is about computations, which use no edge;
  `embed_eq_iff` and `embed_full` are about the edges.
* **Kraus and von Raumer**, *A rewriting coherence theorem with applications in
  homotopy type theory* (arXiv 2107.01594).  For an abstract terminating
  2-polygraph with chosen fillers of its local peaks, closed under congruence
  and cancelling inverses, every pair of parallel zigzags is filled (Theorem 14;
  its version in type theory, Theorem 30, is formalised in Agda).  That is the
  Newman route, for any rewriting system.  We do not use their theorem.
* **Ikebuchi**, *Homological invariants of higher-order equational theories*
  (arXiv 2505.10149).  Critical branchings give a homotopy basis for a complete
  higher-order rewriting system (Theorem 30), and this bounds the number of
  equations a theory needs.  Beta and eta are strict there: rewriting acts on
  terms modulo beta-eta.  Here beta and eta steps are the 2-cells studied.
* **Martínez-Rivillas, Ramos and de Queiroz**, *A theory of a two-dimensional
  typed lambda calculus* (arXiv 2609.19479).  Their 2-cells include naturality
  squares for beta and eta but no triangle that identifies a beta step with an
  eta step, and a parity invariant shows that the two are different (Corollary
  7.5).  `PathEq.app_triangle` is the identification that fails there.  It holds
  here because `lam_triangle` is a rule; see `Independence.lean`.

What this folder adds to these, as far as we have compared them: a proof checked
in Lean for the calculus of `Syntax.lean`, with the assumption reduced to two
named triangles, and a proof that both are needed.  A literature search in
December 2026 found no earlier machine-checked proof and no earlier proof that
both are needed.  It did not cover everything, so we make no claim of priority.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}} {Γ Δ Θ : Ctx} {A B : Ty}

/-! ## Path terms up to provable equality -/

/-- Path terms up to `PathEq`. -/
def Hom (a b : Tm G Γ A) : Type u :=
  Quotient (α := PathTm a b) ⟨PathEq, .rfl, .sym, .tr⟩

namespace Hom

/-- The class of a path term. -/
def mk {a b : Tm G Γ A} (p : PathTm a b) : Hom a b := Quotient.mk _ p

theorem sound {a b : Tm G Γ A} {p q : PathTm a b} (h : PathEq p q) : mk p = mk q :=
  Quotient.sound h

theorem exact {a b : Tm G Γ A} {p q : PathTm a b} (h : mk p = mk q) : PathEq p q :=
  Quotient.exact h

/-- The class of the reflexive path term. -/
def refl (a : Tm G Γ A) : Hom a a := mk (.refl a)

/-- The inverse of a class. -/
def symm {a b : Tm G Γ A} : Hom a b → Hom b a :=
  Quotient.lift (fun p => mk p.symm) fun _ _ h => sound (.symm_congr h)

/-- Composition of classes, written `p ⬝ q`. -/
def trans {a b c : Tm G Γ A} : Hom a b → Hom b c → Hom a c :=
  Quotient.lift₂ (fun p q => mk (p.trans q)) fun _ _ _ _ h h' => sound (.trans_congr h h')

@[inherit_doc] scoped infixl:70 " ⬝ " => Hom.trans

/-- The class of a pair. -/
def pair {a a' : Tm G Γ A} {b b' : Tm G Γ B} :
    Hom a a' → Hom b b' → Hom (Tm.pair a b) (.pair a' b') :=
  Quotient.lift₂ (fun p q => mk (p.pair q)) fun _ _ _ _ h h' => sound (.pair_congr h h')

/-- The first projection of a class. -/
def fst {a a' : Tm G Γ (.prod A B)} : Hom a a' → Hom a.fst a'.fst :=
  Quotient.lift (fun p => mk p.fst) fun _ _ h => sound (.fst_congr h)

/-- The second projection of a class. -/
def snd {a a' : Tm G Γ (.prod A B)} : Hom a a' → Hom a.snd a'.snd :=
  Quotient.lift (fun p => mk p.snd) fun _ _ h => sound (.snd_congr h)

/-- Abstraction on classes. -/
def lam {b b' : Tm G (A :: Γ) B} : Hom b b' → Hom (Tm.lam b) (.lam b') :=
  Quotient.lift (fun p => mk p.lam) fun _ _ h => sound (.lam_congr h)

/-- Application on classes. -/
def app {f f' : Tm G Γ (.arr A B)} {a a' : Tm G Γ A} :
    Hom f f' → Hom a a' → Hom (Tm.app f a) (.app f' a') :=
  Quotient.lift₂ (fun p q => mk (p.app q)) fun _ _ _ _ h h' => sound (.app_congr h h')

/-- Renaming on classes. -/
def ren {a b : Tm G Γ A} (p : Hom a b) (ρ : Ren Γ Δ) : Hom (a.ren ρ) (b.ren ρ) :=
  Quotient.lift (fun p => mk (p.ren ρ)) (fun _ _ (h : PathEq _ _) => sound (h.ren ρ)) p

/-- An equality of points. -/
def ofEq {a b : Tm G Γ A} (h : a = b) : Hom a b := h ▸ refl a

section Laws

variable {a b c d : Tm G Γ A}

theorem assoc (p : Hom a b) (q : Hom b c) (r : Hom c d) : p ⬝ q ⬝ r = p ⬝ (q ⬝ r) := by
  induction p using Quotient.ind; induction q using Quotient.ind; induction r using Quotient.ind
  exact sound (.assoc _ _ _)

@[simp] theorem refl_trans (p : Hom a b) : refl a ⬝ p = p := by
  induction p using Quotient.ind; exact sound (.refl_trans _)

@[simp] theorem trans_refl (p : Hom a b) : p ⬝ refl b = p := by
  induction p using Quotient.ind; exact sound (.trans_refl _)

@[simp] theorem trans_symm (p : Hom a b) : p ⬝ p.symm = refl a := by
  induction p using Quotient.ind; exact sound (.trans_symm _)

@[simp] theorem symm_trans (p : Hom a b) : p.symm ⬝ p = refl b := by
  induction p using Quotient.ind; exact sound (.symm_trans _)

theorem cancel_right {p q : Hom a b} (r : Hom b c) (h : p ⬝ r = q ⬝ r) : p = q := by
  have := congrArg (· ⬝ r.symm) h
  simpa [assoc] using this

theorem cancel_left {p q : Hom b c} (r : Hom a b) (h : r ⬝ p = r ⬝ q) : p = q := by
  have := congrArg (r.symm ⬝ ·) h
  simpa [← assoc] using this

theorem pair_trans {a a' a'' : Tm G Γ A} {b b' b'' : Tm G Γ B} (p : Hom a a') (p' : Hom a' a'')
    (q : Hom b b') (q' : Hom b' b'') : (p ⬝ p').pair (q ⬝ q') = p.pair q ⬝ p'.pair q' := by
  induction p using Quotient.ind; induction p' using Quotient.ind
  induction q using Quotient.ind; induction q' using Quotient.ind
  exact sound (.pair_trans _ _ _ _)

theorem fst_trans {a a' a'' : Tm G Γ (.prod A B)} (p : Hom a a') (q : Hom a' a'') :
    (p ⬝ q).fst = p.fst ⬝ q.fst := by
  induction p using Quotient.ind; induction q using Quotient.ind; exact sound (.fst_trans _ _)

theorem snd_trans {a a' a'' : Tm G Γ (.prod A B)} (p : Hom a a') (q : Hom a' a'') :
    (p ⬝ q).snd = p.snd ⬝ q.snd := by
  induction p using Quotient.ind; induction q using Quotient.ind; exact sound (.snd_trans _ _)

theorem lam_trans {b b' b'' : Tm G (A :: Γ) B} (p : Hom b b') (q : Hom b' b'') :
    (p ⬝ q).lam = p.lam ⬝ q.lam := by
  induction p using Quotient.ind; induction q using Quotient.ind; exact sound (.lam_trans _ _)

theorem app_trans {f f' f'' : Tm G Γ (.arr A B)} {a a' a'' : Tm G Γ A} (p : Hom f f')
    (p' : Hom f' f'') (q : Hom a a') (q' : Hom a' a'') :
    (p ⬝ p').app (q ⬝ q') = p.app q ⬝ p'.app q' := by
  induction p using Quotient.ind; induction p' using Quotient.ind
  induction q using Quotient.ind; induction q' using Quotient.ind
  exact sound (.app_trans _ _ _ _)

@[simp] theorem pair_refl (a : Tm G Γ A) (b : Tm G Γ B) :
    (refl a).pair (refl b) = refl (.pair a b) := sound (.pair_refl _ _)
@[simp] theorem fst_refl (a : Tm G Γ (.prod A B)) : (refl a).fst = refl a.fst :=
  sound (.fst_refl _)
@[simp] theorem snd_refl (a : Tm G Γ (.prod A B)) : (refl a).snd = refl a.snd :=
  sound (.snd_refl _)
@[simp] theorem lam_refl (b : Tm G (A :: Γ) B) : (refl b).lam = refl (.lam b) :=
  sound (.lam_refl _)
@[simp] theorem app_refl (f : Tm G Γ (.arr A B)) (a : Tm G Γ A) :
    (refl f).app (refl a) = refl (.app f a) := sound (.app_refl _ _)
@[simp] theorem ren_refl (a : Tm G Γ A) (ρ : Ren Γ Δ) : (refl a).ren ρ = refl (a.ren ρ) := rfl

theorem ren_trans (p : Hom a b) (q : Hom b c) (ρ : Ren Γ Δ) :
    (p ⬝ q).ren ρ = p.ren ρ ⬝ q.ren ρ := by
  induction p using Quotient.ind; induction q using Quotient.ind; rfl

theorem fst_ren {a b : Tm G Γ (.prod A B)} (p : Hom a b) (ρ : Ren Γ Δ) :
    p.fst.ren ρ = (p.ren ρ).fst := by
  induction p using Quotient.ind; rfl

theorem snd_ren {a b : Tm G Γ (.prod A B)} (p : Hom a b) (ρ : Ren Γ Δ) :
    p.snd.ren ρ = (p.ren ρ).snd := by
  induction p using Quotient.ind; rfl

theorem pair_ren {a a' : Tm G Γ A} {b b' : Tm G Γ B} (p : Hom a a') (q : Hom b b')
    (ρ : Ren Γ Δ) : (p.pair q).ren ρ = (p.ren ρ).pair (q.ren ρ) := by
  induction p using Quotient.ind; induction q using Quotient.ind; rfl

theorem lam_ren {a b : Tm G (A :: Γ) B} (p : Hom a b) (ρ : Ren Γ Δ) :
    p.lam.ren ρ = (p.ren ρ.lift).lam := by
  induction p using Quotient.ind; rfl

theorem app_ren {f g : Tm G Γ (.arr A B)} {a b : Tm G Γ A} (p : Hom f g) (q : Hom a b)
    (ρ : Ren Γ Δ) : (p.app q).ren ρ = (p.ren ρ).app (q.ren ρ) := by
  induction p using Quotient.ind; induction q using Quotient.ind; rfl

/-! ### Equalities of points -/

@[simp] theorem ofEq_rfl (h : a = a) : ofEq h = refl a := rfl
@[simp] theorem ofEq_trans (h : a = b) (h' : b = c) : ofEq h ⬝ ofEq h' = ofEq (h.trans h') := by
  subst h h'; simp
@[simp] theorem ofEq_trans_assoc (h : a = b) (h' : b = c) (p : Hom c d) :
    ofEq h ⬝ (ofEq h' ⬝ p) = ofEq (h.trans h') ⬝ p := by
  subst h h'; simp
@[simp] theorem ofEq_symm (h : a = b) : (ofEq h).symm = ofEq h.symm := by
  subst h; exact (refl_trans _).symm.trans (trans_symm _)
@[simp] theorem ofEq_ren (h : a = b) (ρ : Ren Γ Δ) :
    (ofEq h).ren ρ = ofEq (congrArg (Tm.ren · ρ) h) := by subst h; rfl
@[simp] theorem ofEq_fst {a b : Tm G Γ (.prod A B)} (h : a = b) :
    (ofEq h).fst = ofEq (congrArg Tm.fst h) := by subst h; simp
@[simp] theorem ofEq_snd {a b : Tm G Γ (.prod A B)} (h : a = b) :
    (ofEq h).snd = ofEq (congrArg Tm.snd h) := by subst h; simp
@[simp] theorem ofEq_lam {a b : Tm G (A :: Γ) B} (h : a = b) :
    (ofEq h).lam = ofEq (congrArg Tm.lam h) := by subst h; simp
@[simp] theorem ofEq_app {f g : Tm G Γ (.arr A B)} {a b : Tm G Γ A} (h : f = g) (h' : a = b) :
    (ofEq h).app (ofEq h') = ofEq (by rw [h, h']) := by subst h h'; simp
@[simp] theorem ofEq_app_refl {f g : Tm G Γ (.arr A B)} {a : Tm G Γ A} (h : f = g) :
    (ofEq h).app (refl a) = ofEq (by rw [h]) := by subst h; simp
@[simp] theorem ofEq_pair {a a' : Tm G Γ A} {b b' : Tm G Γ B} (h : a = a') (h' : b = b') :
    (ofEq h).pair (ofEq h') = ofEq (by rw [h, h']) := by subst h h'; simp

/-- Two classes that agree over an equality of their end points. -/
theorem mk_over {a b a' b' : Tm G Γ A} (ha : a = a') (hb : b = b') {p : PathTm a b}
    {q : PathTm a' b'} (h : HEq p q) : mk p ⬝ ofEq hb = ofEq ha ⬝ mk q := by
  subst ha hb; cases h; simp

theorem ren_ren (p : Hom a b) (ρ : Ren Γ Δ) (δ : Ren Δ Θ) :
    (p.ren ρ).ren δ ⬝ ofEq (Tm.ren_ren b ρ δ) =
      ofEq (Tm.ren_ren a ρ δ) ⬝ p.ren (fun A x => δ A (ρ A x)) := by
  induction p using Quotient.ind
  exact mk_over _ _ (PathTm.ren_ren _ ρ δ)

end Laws

/-! ### Beta and eta -/

/-- The class of the first beta rule for pairs. -/
def fstBeta (a : Tm G Γ A) (b : Tm G Γ B) : Hom (Tm.pair a b).fst a := mk (.fstBeta a b)
/-- The class of the second beta rule for pairs. -/
def sndBeta (a : Tm G Γ A) (b : Tm G Γ B) : Hom (Tm.pair a b).snd b := mk (.sndBeta a b)
/-- The class of the eta rule for pairs. -/
def pairEta (a : Tm G Γ (.prod A B)) : Hom a (.pair a.fst a.snd) := mk (.pairEta a)
/-- The class of the beta rule for functions. -/
def beta (b : Tm G (A :: Γ) B) (a : Tm G Γ A) {c : Tm G Γ B} (h : c = b.subst (inst a)) :
    Hom (.app (.lam b) a) c := mk (.beta b a h)
/-- The class of the eta rule for functions. -/
def eta (f : Tm G Γ (.arr A B)) {c : Tm G Γ (.arr A B)}
    (h : c = .lam (.app (f.ren wk) (.var .zero))) : Hom f c := mk (.eta f h)

theorem of_conj {a a' b b' : Tm G Γ A} {p : Hom a b} {h : Hom a a'} {q : Hom a' b'}
    {h' : Hom b b'} (e : p = h ⬝ (q ⬝ h'.symm)) : p ⬝ h' = h ⬝ q := by
  subst e; simp [assoc]

theorem fstBeta_nat {a a' : Tm G Γ A} {b b' : Tm G Γ B} (p : Hom a a') (q : Hom b b') :
    (p.pair q).fst ⬝ fstBeta a' b' = fstBeta a b ⬝ p := by
  induction p using Quotient.ind; induction q using Quotient.ind
  exact of_conj (sound (.fst_beta _ _))

theorem sndBeta_nat {a a' : Tm G Γ A} {b b' : Tm G Γ B} (p : Hom a a') (q : Hom b b') :
    (p.pair q).snd ⬝ sndBeta a' b' = sndBeta a b ⬝ q := by
  induction p using Quotient.ind; induction q using Quotient.ind
  exact of_conj (sound (.snd_beta _ _))

theorem pairEta_nat {a a' : Tm G Γ (.prod A B)} (p : Hom a a') :
    p ⬝ pairEta a' = pairEta a ⬝ p.fst.pair p.snd := by
  induction p using Quotient.ind
  exact of_conj (sound (.pair_eta _))

theorem eta_nat {f f' : Tm G Γ (.arr A B)} (p : Hom f f') :
    p ⬝ eta f' rfl = eta f rfl ⬝ ((p.ren wk).app (refl (.var .zero))).lam := by
  induction p using Quotient.ind
  exact of_conj (sound (.eta _))

theorem beta_ofEq (b : Tm G (A :: Γ) B) (a : Tm G Γ A) {c c' : Tm G Γ B}
    (h : c = b.subst (inst a)) (h' : c = c') : beta b a h ⬝ ofEq h' = beta b a (h' ▸ h) := by
  subst h'; simp

theorem eta_ofEq (f : Tm G Γ (.arr A B)) {c c' : Tm G Γ (.arr A B)}
    (h : c = .lam (.app (f.ren wk) (.var .zero))) (h' : c = c') :
    eta f h ⬝ ofEq h' = eta f (h' ▸ h) := by
  subst h'; simp

/-! ### The triangles

`pair_triangle` and `lam_triangle` are the rules; the other two follow, because
a unit and a counit that are invertible satisfy both triangle laws as soon as
they satisfy one. -/

theorem pair_triangle (a : Tm G Γ A) (b : Tm G Γ B) :
    pairEta (.pair a b) ⬝ (fstBeta a b).pair (sndBeta a b) = refl _ :=
  sound (.pair_triangle a b)

theorem lam_triangle (b : Tm G (A :: Γ) B) :
    eta (.lam b) rfl ⬝ (beta (b.ren (Ren.lift wk)) (.var .zero) b.ren_lift_wk_inst.symm).lam =
      refl _ :=
  sound (.lam_triangle b)

/-- `fst` of pair-eta undoes the first beta step. -/
theorem fst_triangle (a : Tm G Γ (.prod A B)) : (pairEta a).fst ⬝ fstBeta a.fst a.snd = refl _ := by
  have h := congrArg Hom.fst (pair_triangle a.fst a.snd)
  rw [fst_trans, fst_refl] at h
  have h₁ : (pairEta (.pair a.fst a.snd)).fst ⬝ fstBeta _ _ = refl _ := by
    refine cancel_right (fstBeta a.fst a.snd) ?_
    rw [assoc, ← fstBeta_nat (fstBeta _ _) (sndBeta _ _), ← assoc, h]
  have h₂ := congrArg Hom.fst (pairEta_nat (pairEta a))
  rw [fst_trans, fst_trans] at h₂
  have h₃ := cancel_left _ h₂
  rw [h₃] at h₁
  refine cancel_right (pairEta a).fst ?_
  rw [assoc, ← fstBeta_nat _ (pairEta a).snd, h₁, refl_trans]
  simp

/-- `snd` of pair-eta undoes the second beta step. -/
theorem snd_triangle (a : Tm G Γ (.prod A B)) : (pairEta a).snd ⬝ sndBeta a.fst a.snd = refl _ := by
  have h := congrArg Hom.snd (pair_triangle a.fst a.snd)
  rw [snd_trans, snd_refl] at h
  have h₁ : (pairEta (.pair a.fst a.snd)).snd ⬝ sndBeta _ _ = refl _ := by
    refine cancel_right (sndBeta a.fst a.snd) ?_
    rw [assoc, ← sndBeta_nat (fstBeta _ _) (sndBeta _ _), ← assoc, h]
  have h₂ := congrArg Hom.snd (pairEta_nat (pairEta a))
  rw [snd_trans, snd_trans] at h₂
  have h₃ := cancel_left _ h₂
  rw [h₃] at h₁
  refine cancel_right (pairEta a).snd ?_
  rw [assoc, ← sndBeta_nat (pairEta a).fst _, h₁, refl_trans]
  simp

/-- The rule `beta`, with the results given up to an equation. -/
theorem beta_nat {b b' : Tm G (A :: Γ) B} (p : PathTm b b') (a : Tm G Γ A) {c c' : Tm G Γ B}
    (h : c = b.subst (inst a)) (h' : c' = b'.subst (inst a)) {m : PathTm c c'}
    (hm : HEq (p.subst (inst a)) m) :
    (mk p).lam.app (refl a) ⬝ beta b' a h' = beta b a h ⬝ mk m :=
  of_conj (sound (.beta' p a h h' hm))

/-- Eta at a function, applied to an argument, is undone by beta. -/
theorem app_triangle (f : Tm G Γ (.arr A B)) (a : Tm G Γ A)
    (h : .app f a = (Tm.app (f.ren wk) (.var .zero)).subst (inst a)) :
    (eta f rfl).app (refl a) ⬝ beta _ a h = refl _ := by
  -- first at an abstraction, from `lam_triangle`
  have h₁ : ∀ (b : Tm G (A :: Γ) B)
      (h : .app (.lam b) a = (Tm.app ((Tm.lam b).ren wk) (.var .zero)).subst (inst a)),
      (eta (.lam b) rfl).app (refl a) ⬝ beta _ a h = refl _ := by
    intro b h
    have e : (eta (.lam b) rfl).app (refl a) ⬝ (beta (b.ren (Ren.lift wk)) (.var .zero)
        b.ren_lift_wk_inst.symm).lam.app (refl a) = refl _ :=
      (app_trans _ _ _ _).symm.trans <|
        (congr (congrArg Hom.app (lam_triangle b)) (refl_trans _)).trans (app_refl _ _)
    refine cancel_right (beta b a rfl) ?_
    have k : HEq ((PathTm.beta (b.ren (Ren.lift wk)) (.var .zero)
        b.ren_lift_wk_inst.symm).subst (inst a)) (PathTm.beta b a rfl) := by
      refine heq_beta ?_ rfl rfl _ _
      rw [Tm.subst_ren]
      refine Eq.trans ?_ b.subst_var
      congr 1; funext C x; cases x <;> rfl
    rw [assoc]
    refine (congrArg (_ ⬝ ·) (beta_nat _ a h rfl k).symm).trans ?_
    rw [← assoc]
    exact congrArg (· ⬝ _) e
  -- then at any `f`, by naturality along `eta f`
  have h₂ := cancel_left _ (eta_nat (eta f rfl))
  have h₃ := h₁ (.app (f.ren wk) (.var .zero))
    (congrArg (Tm.app · a) (Tm.subst_wk_inst (.lam (.app (f.ren wk) (.var .zero))) a).symm)
  rw [h₂] at h₃
  have k : HEq ((((PathTm.eta f rfl).ren wk).app (.refl (.var .zero))).subst (inst a))
      ((PathTm.eta f rfl).app (.refl a)) :=
    heq_app (Tm.subst_wk_inst _ _) (Tm.subst_wk_inst _ _) rfl rfl
      ((PathTm.eta f rfl).subst_wk_inst a) .rfl
  have h₄ := (beta_nat _ a h _ k).symm.trans h₃
  refine cancel_right ((eta f rfl).app (refl a)) ?_
  rw [assoc, refl_trans]
  exact (congrArg (_ ⬝ ·) h₄).trans (trans_refl _)

end Hom

namespace PathEq

/-- Pair-eta, then the first beta step inside `fst`. -/
theorem fst_triangle (a : Tm G Γ (.prod A B)) :
    PathEq ((PathTm.pairEta a).fst.trans (.fstBeta a.fst a.snd)) (.refl a.fst) :=
  Hom.exact (Hom.fst_triangle a)

/-- Pair-eta, then the second beta step inside `snd`. -/
theorem snd_triangle (a : Tm G Γ (.prod A B)) :
    PathEq ((PathTm.pairEta a).snd.trans (.sndBeta a.fst a.snd)) (.refl a.snd) :=
  Hom.exact (Hom.snd_triangle a)

/-- Eta at a function, applied to an argument, then beta. -/
theorem app_triangle (f : Tm G Γ (.arr A B)) (a : Tm G Γ A)
    (h : .app f a = (Tm.app (f.ren wk) (.var .zero)).subst (inst a)) :
    PathEq (((PathTm.eta f (Eq.refl _)).app (.refl a)).trans (.beta _ a h)) (.refl (.app f a)) :=
  Hom.exact (Hom.app_triangle f a h)

end PathEq

/-! ## The action of a term on classes -/

/-- Extend a family of classes under a binder. -/
def homLift {σ τ : Sub G Γ Δ} (q : ∀ A x, Hom (σ A x) (τ A x)) :
    ∀ A x, Hom (σ.lift (B := B) A x) (τ.lift (B := B) A x)
  | _, .zero => .refl _
  | _, .succ x => (q _ x).ren wk

/-- `Tm.act` on classes. -/
def Tm.actH : {Γ Δ : Ctx} → {A : Ty} → (t : Tm G Γ A) → {σ τ : Sub G Γ Δ} →
    (∀ A x, Hom (σ A x) (τ A x)) → Hom (t.subst σ) (t.subst τ)
  | _, _, _, .var x, _, _, q => q _ x
  | _, _, _, .vertex v, _, _, _ => .refl (.vertex v)
  | _, _, _, .pair a b, _, _, q => .pair (a.actH q) (b.actH q)
  | _, _, _, .fst a, _, _, q => .fst (a.actH q)
  | _, _, _, .snd a, _, _, q => .snd (a.actH q)
  | _, _, _, .lam b, _, _, q => .lam (b.actH (homLift q))
  | _, _, _, .app f a, _, _, q => .app (f.actH q) (a.actH q)

theorem Tm.mk_act (t : Tm G Γ A) : ∀ {Δ : Ctx} {σ τ : Sub G Γ Δ} (q : SubPath σ τ),
    Hom.mk (t.act q) = t.actH fun A x => Hom.mk (q A x) := by
  induction t with
  | var x => exact fun _ => rfl
  | vertex v => exact fun _ => rfl
  | pair a b ih ih' => exact fun q => congr (congrArg Hom.pair (ih q)) (ih' q)
  | fst a ih => exact fun q => congrArg Hom.fst (ih q)
  | snd a ih => exact fun q => congrArg Hom.snd (ih q)
  | app f a ih ih' => exact fun q => congr (congrArg Hom.app (ih q)) (ih' q)
  | lam b ih =>
      refine fun q => congrArg Hom.lam ((ih q.lift).trans (congrArg b.actH ?_))
      funext A x; cases x <;> rfl

/-- Substitute `σ`, and `a` for the most recent variable. -/
def Sub.cons (σ : Sub G Γ Δ) (a : Tm G Δ A) : Sub G (A :: Γ) Δ
  | _, .zero => a
  | _, .succ x => σ _ x

/-- Vary only the most recent variable. -/
def homCons (σ : Sub G Γ Δ) {a a' : Tm G Δ A} (q : Hom a a') :
    ∀ C x, Hom (σ.cons a C x) (σ.cons a' C x)
  | _, .zero => q
  | _, .succ x => .refl (σ _ x)

/-- Substitute and then rename. -/
abbrev Sub.ren (σ : Sub G Γ Δ) (ρ : Ren Δ Θ) : Sub G Γ Θ := fun A x => (σ A x).ren ρ

theorem Sub.lift_inst_ren (σ : Sub G Γ Δ) (ρ : Ren Δ Θ) (u : Tm G Θ A) :
    (fun C x => (σ.lift C x).subst fun D y => inst u D (ρ.lift D y)) = (σ.ren ρ).cons u := by
  funext C x
  cases x with
  | zero => rfl
  | succ x =>
      exact (Tm.subst_ren _ _ _).trans ((Tm.subst_ren _ ρ _).symm.trans (Tm.subst_var _))

theorem Tm.subst_cons_eq (b : Tm G (A :: Γ) B) (σ : Sub G Γ Δ) (ρ : Ren Δ Θ) (a : Tm G Θ A) :
    b.subst ((σ.ren ρ).cons a) = ((b.subst σ.lift).ren ρ.lift).subst (inst a) := by
  rw [Tm.subst_ren, Tm.subst_subst]
  exact congrArg _ (σ.lift_inst_ren ρ a).symm

/-- The beta step that contracts a substituted abstraction. -/
def betaS (b : Tm G (A :: Γ) B) (σ : Sub G Γ Δ) (ρ : Ren Δ Θ) (a : Tm G Θ A) :
    Hom (.app (((Tm.lam b).subst σ).ren ρ) a) (b.subst ((σ.ren ρ).cons a)) :=
  .beta _ a (b.subst_cons_eq σ ρ a)

/-- Vary only the most recent variable. -/
def consPath (σ : Sub G Γ Δ) {a a' : Tm G Δ A} (q : PathTm a a') : SubPath (σ.cons a) (σ.cons a')
  | _, .zero => q
  | _, .succ x => .refl (σ _ x)

open Hom in
theorem betaS_act (b : Tm G (A :: Γ) B) (σ : Sub G Γ Δ) (ρ : Ren Δ Θ) {a a' : Tm G Θ A}
    (q : Hom a a') : (Hom.refl _).app q ⬝ betaS b σ ρ a' =
      betaS b σ ρ a ⬝ b.actH (homCons (σ.ren ρ) q) := by
  induction q using Quotient.ind with | _ q =>
  have h : PathEqOver (b.act fun C x => (σ.lift C x).act fun D y => instPath q D (ρ.lift D y))
      (b.act (consPath (σ.ren ρ) q)) := by
    refine .act b (σ.lift_inst_ren ρ a) (σ.lift_inst_ren ρ a') fun C x => ?_
    cases x with
    | zero => exact ⟨_, .rfl, .rfl _⟩
    | succ x =>
        have k : (σ C x).subst (fun D y => (.var (ρ D y) : Tm G Θ D)) = (σ C x).ren ρ :=
          (Tm.subst_ren _ ρ _).symm.trans (Tm.subst_var _)
        refine PathEqOver.of_heq_left (p := (σ C x).act fun D y => .refl (.var (ρ D y))) ?_
          ((σ C x).ren_act wk fun D y => instPath q D (ρ.lift D y)).symm
          (Tm.subst_ren (σ C x) wk fun D y => inst a D (ρ.lift D y)).symm
          (Tm.subst_ren (σ C x) wk fun D y => inst a' D (ρ.lift D y)).symm
        have l := (σ C x).act_refl fun D y => (.var (ρ D y) : Tm G Θ D)
        exact PathEqOver.of_heq_right ⟨_, .rfl, l⟩ (heq_refl k) k k
  obtain ⟨r, hr, k⟩ := h.of_heq_left
    (((b.subst σ.lift).ren_act ρ.lift (instPath q)).trans (b.subst_act σ.lift _)).symm
    ((Tm.subst_subst _ _ _).symm.trans (Tm.subst_ren _ _ _).symm)
    ((Tm.subst_subst _ _ _).symm.trans (Tm.subst_ren _ _ _).symm)
  have m : mk r = b.actH (homCons (σ.ren ρ) (mk q)) := by
    refine (sound k).trans ((b.mk_act _).trans (congrArg b.actH ?_))
    funext C x; cases x <;> rfl
  exact (of_conj (sound (.beta_act' _ q _ _ hr))).trans (congrArg (_ ⬝ ·) m)

open Hom in
theorem betaS_ren (b : Tm G (A :: Γ) B) (σ : Sub G Γ Δ) (ρ : Ren Δ Θ) {Ξ : Ctx} (δ : Ren Θ Ξ)
    (a : Tm G Θ A) (h : ((((Tm.lam b).subst σ).ren ρ).ren δ) =
      ((Tm.lam b).subst σ).ren fun C x => δ C (ρ C x))
    (h' : (b.subst ((σ.ren ρ).cons a)).ren δ =
      b.subst ((σ.ren fun C x => δ C (ρ C x)).cons (a.ren δ))) :
    (betaS b σ ρ a).ren δ ⬝ ofEq h' =
      (ofEq h).app (refl _) ⬝ betaS b σ (fun C x => δ C (ρ C x)) (a.ren δ) := by
  rw [ofEq_app_refl]
  exact mk_over _ _ (heq_beta (by rw [Tm.ren_ren, Ren.lift_comp]) rfl h' _ _)

open Hom in
/-- Contracting an abstraction commutes with a path of its body. -/
theorem betaS_nat {b b' : Tm G (A :: Γ) B} (p : PathTm b b') (σ : Sub G Γ Δ) (ρ : Ren Δ Θ)
    (a : Tm G Θ A) : (mk ((p.lam.subst σ).ren ρ)).app (refl a) ⬝ betaS b' σ ρ a =
      betaS b σ ρ a ⬝ mk (p.subst ((σ.ren ρ).cons a)) := by
  refine beta_nat ((p.subst σ.lift).ren ρ.lift) a _ _ ?_
  refine (PathTm.subst_ren _ _ _).trans ((PathTm.subst_subst _ _ _).trans ?_)
  rw [σ.lift_inst_ren ρ a]

theorem PathTm.subst_var_ren {a b : Tm G Γ A} (p : PathTm a b) (ρ : Ren Γ Δ) :
    HEq (p.subst fun C x => (.var (ρ C x) : Tm G Δ C)) (p.ren ρ) :=
  (p.subst_ren ρ _).symm.trans (p.ren ρ).subst_var

/-- Rename a family of classes and fix the most recent variable. -/
def homUnder {σ τ : Sub G Γ Δ} (q : ∀ A x, Hom (σ A x) (τ A x)) (ρ : Ren Δ Θ) (a : Tm G Θ A) :
    ∀ C x, Hom ((σ.ren ρ).cons a C x) ((τ.ren ρ).cons a C x)
  | _, .zero => .refl a
  | _, .succ x => (q _ x).ren ρ

open Hom in
/-- Contracting a substituted abstraction commutes with a path of the substitution. -/
theorem betaS_env (b : Tm G (A :: Γ) B) {σ τ : Sub G Γ Δ} (q : ∀ A x, Hom (σ A x) (τ A x))
    (ρ : Ren Δ Θ) (a : Tm G Θ A) :
    (((Tm.lam b).actH q).ren ρ).app (refl a) ⬝ betaS b τ ρ a =
      betaS b σ ρ a ⬝ b.actH (homUnder q ρ a) := by
  obtain ⟨r, rfl⟩ : ∃ r : SubPath σ τ, q = fun A x => mk (r A x) :=
    ⟨fun A x => (Quotient.exists_rep (q A x)).choose,
      funext fun A => funext fun x => (Quotient.exists_rep (q A x)).choose_spec.symm⟩
  let s : SubPath ((σ.ren ρ).cons a) ((τ.ren ρ).cons a)
    | _, .zero => .refl a
    | _, .succ x => (r _ x).ren ρ
  have hs : (fun C x => mk (s C x)) = homUnder (fun A x => mk (r A x)) ρ a := by
    funext C x; cases x <;> rfl
  rw [← hs, ← Tm.mk_act, ← Tm.mk_act]
  refine beta_nat ((b.act r.lift).ren ρ.lift) a _ _ ?_
  refine (PathTm.subst_ren _ _ _).trans ((b.act_subst r.lift _).trans ?_)
  refine b.act_heq (σ.lift_inst_ren ρ a) (τ.lift_inst_ren ρ a) fun C x => ?_
  cases x with
  | zero => rfl
  | succ x => exact ((r C x).subst_ren wk _).trans ((r C x).subst_var_ren ρ)

/-! ### Identity renamings -/

theorem Tm.ren_id (t : Tm G Γ A) : (t.ren fun _ x => x) = t :=
  (Tm.subst_var _).symm.trans ((Tm.subst_ren _ _ _).trans (Tm.subst_var _))

namespace Hom

theorem ren_id {a b : Tm G Γ A} (p : Hom a b) :
    (p.ren fun _ x => x) ⬝ ofEq b.ren_id = ofEq a.ren_id ⬝ p := by
  induction p using Quotient.ind with | _ p =>
  exact mk_over _ _ ((p.ren fun _ x => x).subst_var.symm.trans
    ((p.subst_ren (fun _ x => x) _).trans p.subst_var))

end Hom

/-! ## The logical relation -/

open Hom

/-- What a value gives at a term `t`: another term, and a class of paths from `t` to it. -/
@[ext] structure NF (t : Tm G Γ A) where
  tm : Tm G Γ A
  hom : Hom t tm

theorem NF.ext' {t : Tm G Γ A} {x y : NF t} (h : x.tm = y.tm) (h' : x.hom ⬝ ofEq h = y.hom) :
    x = y := by
  obtain ⟨n, p⟩ := x
  obtain ⟨m, q⟩ := y
  cases h
  simp at h'
  rw [h']

/-- Precompose with a path. -/
def NF.star {t t' : Tm G Γ A} (p : Hom t t') (x : NF t') : NF t := ⟨x.tm, p ⬝ x.hom⟩

/-- Renaming acts on the term and on the path. -/
def NF.ren {t : Tm G Γ A} (x : NF t) (ρ : Ren Γ Δ) : NF (t.ren ρ) := ⟨x.tm.ren ρ, x.hom.ren ρ⟩

/-- Pair-eta, followed by a path in each component. -/
def NF.pair {t : Tm G Γ (.prod A B)} (x : NF t.fst) (y : NF t.snd) : NF t :=
  ⟨.pair x.tm y.tm, pairEta t ⬝ x.hom.pair y.hom⟩

/-- Eta, followed by a path of the body. -/
def NF.lam {t : Tm G Γ (.arr A B)} (x : NF (.app (t.ren wk) (.var .zero))) : NF t :=
  ⟨.lam x.tm, eta t rfl ⬝ x.hom.lam⟩

theorem NF.lam_ren {t : Tm G Γ (.arr A B)} (x : NF (.app (t.ren wk) (.var .zero))) (ρ : Ren Γ Δ)
    (e : (t.ren ρ).ren (wk (B := A)) = (t.ren wk).ren ρ.lift) :
    (NF.star ((ofEq e).app (.refl (.var .zero))) (x.ren ρ.lift)).lam = x.lam.ren ρ := by
  obtain ⟨n, p⟩ := x
  refine NF.ext' rfl ((trans_refl _).trans ?_)
  have h : ((ofEq e).app (.refl (.var .zero)) ⬝ p.ren ρ.lift).lam =
      (ofEq (congrArg (fun f => Tm.lam (.app f (.var .zero))) e)) ⬝ (p.ren ρ.lift).lam :=
    (lam_trans _ _).trans <| congrArg (Hom.trans · _) <|
      (congrArg Hom.lam (ofEq_app_refl e)).trans (ofEq_lam _)
  refine (congrArg (Hom.trans (eta (t.ren ρ) rfl)) h).trans ?_
  refine (assoc _ _ _).symm.trans ((congrArg (Hom.trans · _) (eta_ofEq _ _ _)).trans ?_)
  induction p using Quotient.ind; rfl

/-- Values over the terms of type `A`. -/
structure Val (G : Graph.{u}) (A : Ty) where
  El : ∀ {Γ : Ctx}, Tm G Γ A → Type u
  star : ∀ {Γ : Ctx} {t t' : Tm G Γ A}, Hom t t' → El t' → El t
  ren : ∀ {Γ Δ : Ctx} {t : Tm G Γ A}, El t → (ρ : Ren Γ Δ) → El (t.ren ρ)
  quote : ∀ {Γ : Ctx} {t : Tm G Γ A}, El t → NF t
  reflect : ∀ {Γ : Ctx} {t n : Tm G Γ A}, Hom t n → El t
  star_refl : ∀ {Γ : Ctx} {t : Tm G Γ A} (x : El t), star (.refl t) x = x
  star_star : ∀ {Γ : Ctx} {t t' t'' : Tm G Γ A} (p : Hom t t') (q : Hom t' t'') (x : El t''),
    star p (star q x) = star (p ⬝ q) x
  star_ren : ∀ {Γ Δ : Ctx} {t t' : Tm G Γ A} (p : Hom t t') (x : El t') (ρ : Ren Γ Δ),
    ren (star p x) ρ = star (p.ren ρ) (ren x ρ)
  ren_ren : ∀ {Γ Δ Θ : Ctx} {t : Tm G Γ A} (x : El t) (ρ : Ren Γ Δ) (δ : Ren Δ Θ),
    ren (ren x ρ) δ = star (ofEq (t.ren_ren ρ δ)) (ren x fun C y => δ C (ρ C y))
  ren_id : ∀ {Γ : Ctx} {t : Tm G Γ A} (x : El t), ren x (fun _ y => y) = star (ofEq t.ren_id) x
  quote_star : ∀ {Γ : Ctx} {t t' : Tm G Γ A} (p : Hom t t') (x : El t'),
    quote (star p x) = (quote x).star p
  quote_ren : ∀ {Γ Δ : Ctx} {t : Tm G Γ A} (x : El t) (ρ : Ren Γ Δ),
    quote (ren x ρ) = (quote x).ren ρ
  reflect_star : ∀ {Γ : Ctx} {t t' n : Tm G Γ A} (p : Hom t t') (c : Hom t' n),
    star p (reflect c) = reflect (p ⬝ c)
  reflect_ren : ∀ {Γ Δ : Ctx} {t n : Tm G Γ A} (c : Hom t n) (ρ : Ren Γ Δ),
    ren (reflect c) ρ = reflect (c.ren ρ)

namespace Val

theorem star_ofEq (V : Val G A) {t t' t'' : Tm G Γ A} (h : t = t') (h' : t' = t'')
    (x : V.El t'') : V.star (ofEq h) (V.star (ofEq h') x) = V.star (ofEq (h.trans h')) x := by
  rw [V.star_star, ofEq_trans]

theorem reflect_app_ofEq (V : Val G B) {s f f' : Tm G Γ (.arr A B)} {a b : Tm G Γ A}
    (h : Hom s f) (e : f = f') (q : Hom a b) :
    V.reflect ((h ⬝ ofEq e).app q) = V.reflect (h.app q) := by
  subst e; simp

/-- At the base type a value is a term with a class of paths to it. -/
def base (G : Graph.{u}) : Val G .base where
  El := NF
  star p x := ⟨x.tm, p ⬝ x.hom⟩
  ren x ρ := ⟨x.tm.ren ρ, x.hom.ren ρ⟩
  quote x := x
  reflect c := ⟨_, c⟩
  star_refl x := by simp
  star_star p q x := by simp [assoc]
  star_ren p x ρ := by simp [ren_trans]
  ren_ren x ρ δ := NF.ext' (Tm.ren_ren _ _ _) (Hom.ren_ren _ _ _)
  ren_id x := NF.ext' (Tm.ren_id _) (Hom.ren_id _)
  quote_star _ _ := rfl
  quote_ren _ _ := rfl
  reflect_star _ _ := rfl
  reflect_ren _ _ := rfl

/-- At a product a value is a value of each projection. -/
def prod (V : Val G A) (W : Val G B) : Val G (.prod A B) where
  El t := V.El t.fst × W.El t.snd
  star p x := (V.star p.fst x.1, W.star p.snd x.2)
  ren x ρ := (V.ren x.1 ρ, W.ren x.2 ρ)
  quote x := (V.quote x.1).pair (W.quote x.2)
  reflect c := (V.reflect c.fst, W.reflect c.snd)
  star_refl x := by simp [V.star_refl, W.star_refl]
  star_star p q x := by simp [V.star_star, W.star_star, fst_trans, snd_trans]
  star_ren p x ρ := Prod.ext
    ((V.star_ren _ _ _).trans (congrArg (V.star · _) (fst_ren _ _)))
    ((W.star_ren _ _ _).trans (congrArg (W.star · _) (snd_ren _ _)))
  ren_ren x ρ δ := Prod.ext
    ((V.ren_ren _ _ _).trans (congrArg (V.star · _) (ofEq_fst _).symm))
    ((W.ren_ren _ _ _).trans (congrArg (W.star · _) (ofEq_snd _).symm))
  ren_id x := Prod.ext
    ((V.ren_id _).trans (congrArg (V.star · _) (ofEq_fst _).symm))
    ((W.ren_id _).trans (congrArg (W.star · _) (ofEq_snd _).symm))
  quote_star p x := by
    refine (congr (congrArg NF.pair (V.quote_star _ _)) (W.quote_star _ _)).trans ?_
    simp only [NF.pair, NF.star, pair_trans, ← assoc, pairEta_nat]
  quote_ren x ρ := by
    refine (congr (congrArg NF.pair (V.quote_ren _ _)) (W.quote_ren _ _)).trans ?_
    simp only [NF.pair, NF.ren, ren_trans, pair_ren]
    rfl
  reflect_star p c := by simp [V.reflect_star, W.reflect_star, fst_trans, snd_trans]
  reflect_ren c ρ := Prod.ext
    ((V.reflect_ren _ _).trans (congrArg V.reflect (fst_ren _ _)))
    ((W.reflect_ren _ _).trans (congrArg W.reflect (snd_ren _ _)))

/-- At a function type a value sends values of an argument to values of the
application, in every larger context, and commutes with paths and renamings.

The function is any `s` with a class of paths to the renamed `t`; this keeps
transports out of the definition. -/
structure Arr (V : Val G A) (W : Val G B) {Γ : Ctx} (t : Tm G Γ (.arr A B)) where
  fn : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) {a : Tm G Δ A} {s : Tm G Δ (.arr A B)},
    Hom s (t.ren ρ) → V.El a → W.El (.app s a)
  fn_star : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) {a a' : Tm G Δ A} {s s' : Tm G Δ (.arr A B)}
    (k : Hom s s') (h : Hom s' (t.ren ρ)) (q : Hom a a') (d : V.El a'),
    fn ρ (k ⬝ h) (V.star q d) = W.star (k.app q) (fn ρ h d)
  fn_ren : ∀ {Δ Θ : Ctx} (ρ : Ren Γ Δ) (δ : Ren Δ Θ) {a : Tm G Δ A} {s : Tm G Δ (.arr A B)}
    (h : Hom s (t.ren ρ)) (d : V.El a),
    W.ren (fn ρ h d) δ = fn (fun C x => δ C (ρ C x)) (h.ren δ ⬝ ofEq (t.ren_ren ρ δ)) (V.ren d δ)

theorem Arr.ext {V : Val G A} {W : Val G B} {t : Tm G Γ (.arr A B)} {x y : Arr V W t}
    (h : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) {a : Tm G Δ A} {s : Tm G Δ (.arr A B)}
      (k : Hom s (t.ren ρ)) (d : V.El a), x.fn ρ k d = y.fn ρ k d) : x = y := by
  obtain ⟨f, _, _⟩ := x
  obtain ⟨g, _, _⟩ := y
  have : @f = @g := by
    funext Δ ρ a s k d; exact h ρ k d
  subst this; rfl

theorem Arr.fn_left {V : Val G A} {W : Val G B} {t : Tm G Γ (.arr A B)} (x : Arr V W t)
    (ρ : Ren Γ Δ) {a : Tm G Δ A} {s s' : Tm G Δ (.arr A B)}
    (k : Hom s s') (h : Hom s' (t.ren ρ)) (d : V.El a) :
    x.fn ρ (k ⬝ h) d = W.star (k.app (.refl a)) (x.fn ρ h d) := by
  rw [← x.fn_star, V.star_refl]

/-- The value of a fresh variable. -/
abbrev fresh (V : Val G A) (Γ : Ctx) : V.El (.var .zero : Tm G (A :: Γ) A) := V.reflect (.refl _)

/-- Values at a function type. -/
def arr (V : Val G A) (W : Val G B) : Val G (.arr A B) where
  El := Arr V W
  star p x :=
    { fn := fun ρ _ _ h d => x.fn ρ (h ⬝ p.ren ρ) d
      fn_star := fun ρ _ _ _ _ k h q d => by rw [assoc, x.fn_star]
      fn_ren := fun ρ δ _ _ h d => by
        rw [x.fn_ren, ren_trans, assoc, Hom.ren_ren, ← assoc] }
  ren {_ _ t} x ρ :=
    { fn := fun δ _ _ h d => x.fn (fun C y => δ C (ρ C y)) (h ⬝ ofEq (t.ren_ren ρ δ)) d
      fn_star := fun δ _ _ _ _ k h q d => by rw [assoc, x.fn_star]
      fn_ren := fun δ δ' _ _ h d => by
        rw [x.fn_ren]; simp [ren_trans, assoc]; rfl }
  quote x := (W.quote (x.fn wk (.refl _) (V.fresh _))).lam
  reflect c :=
    { fn := fun ρ _ _ h d => W.reflect ((h ⬝ c.ren ρ).app (V.quote d).hom)
      fn_star := fun ρ _ _ _ _ k h q d => by
        rw [W.reflect_star, V.quote_star, assoc]
        exact congrArg W.reflect (app_trans _ _ _ _)
      fn_ren := fun ρ δ _ _ h d => by
        rw [W.reflect_ren, V.quote_ren, app_ren, ren_trans]
        refine (W.reflect_app_ofEq _ (Tm.ren_ren _ ρ δ) _).symm.trans ?_
        rw [assoc, Hom.ren_ren, ← assoc]
        rfl }
  star_refl x := Arr.ext fun ρ _ _ k d => by simp
  star_star p q x := Arr.ext fun ρ _ _ k d => by simp [ren_trans, assoc]
  star_ren p x ρ := Arr.ext fun δ _ _ k d => by
    dsimp only
    rw [assoc, assoc, Hom.ren_ren]
  ren_ren x ρ δ := Arr.ext fun δ' _ _ k d => by simp [assoc]
  ren_id x := Arr.ext fun ρ _ _ k d => by simp
  quote_star p x := by
    refine (congrArg NF.lam ((congrArg W.quote ?_).trans (W.quote_star
      ((p.ren wk).app (.refl _)) (x.fn wk (.refl _) (V.fresh _))))).trans ?_
    · refine Eq.trans ?_ (x.fn_left _ _ _ _)
      dsimp only
      rw [refl_trans, trans_refl]
    · simp only [NF.lam, NF.star, lam_trans, ← assoc, eta_nat]
  quote_ren {Γ Δ t} x ρ := by
    have e : (t.ren ρ).ren (wk (B := A)) = (t.ren wk).ren ρ.lift := by
      rw [Tm.ren_ren, Tm.ren_ren]; rfl
    have h : x.fn (fun C y => wk (B := A) C (ρ C y)) (.refl _ ⬝ ofEq (t.ren_ren ρ wk))
          (V.fresh Δ) =
        W.star ((ofEq e).app (.refl _)) (W.ren (x.fn wk (.refl _) (V.fresh Γ)) ρ.lift) := by
      rw [x.fn_ren, V.reflect_ren]
      refine Eq.trans ?_ (x.fn_left _ (ofEq e) _ _)
      simp
      rfl
    refine (congrArg NF.lam ((congrArg W.quote h).trans
      ((W.quote_star _ _).trans (congrArg (NF.star _) (W.quote_ren _ _))))).trans ?_
    exact NF.lam_ren _ ρ e
  reflect_star p c := Arr.ext fun ρ _ _ k d => by
    dsimp only
    rw [ren_trans, assoc]
  reflect_ren c ρ := Arr.ext fun δ _ _ k d => by
    dsimp only
    refine Eq.trans ?_ (W.reflect_app_ofEq _ (Tm.ren_ren _ ρ δ) _)
    rw [assoc, assoc, ← Hom.ren_ren]

end Val

/-- Values at every type. -/
def val (G : Graph.{u}) : (A : Ty) → Val G A
  | .base => .base G
  | .prod A B => (val G A).prod (val G B)
  | .arr A B => (val G A).arr (val G B)

/-- A value for each variable, over a substitution. -/
abbrev Env (σ : Sub G Γ Δ) := ∀ A (x : Var Γ A), (val G A).El (σ A x)

/-- Rename an environment. -/
abbrev Env.ren {σ : Sub G Γ Δ} (e : Env σ) (ρ : Ren Δ Θ) : Env (σ.ren ρ) :=
  fun A x => (val G A).ren (e A x) ρ

/-- Extend an environment. -/
def Env.cons {σ : Sub G Γ Δ} (e : Env σ) {a : Tm G Δ A} (d : (val G A).El a) : Env (σ.cons a)
  | _, .zero => d
  | _, .succ x => e _ x

/-- The interpretation of a point term: a value for each environment, natural in
paths of the environment and in renamings. -/
structure Fund (t : Tm G Γ A) where
  ev : ∀ {Δ : Ctx} (σ : Sub G Γ Δ), Env σ → (val G A).El (t.subst σ)
  ev_act : ∀ {Δ : Ctx} {σ τ : Sub G Γ Δ} (q : ∀ A x, Hom (σ A x) (τ A x)) (e : Env τ),
    ev σ (fun A x => (val G A).star (q A x) (e A x)) = (val G A).star (t.actH q) (ev τ e)
  ev_ren : ∀ {Δ Θ : Ctx} (σ : Sub G Γ Δ) (e : Env σ) (δ : Ren Δ Θ),
    (val G A).ren (ev σ e) δ = (val G A).star (ofEq (t.ren_subst σ δ)) (ev (σ.ren δ) (e.ren δ))

theorem Fund.ev_congr {t : Tm G Γ A} (F : Fund t) {σ τ : Sub G Γ Δ} (h : ∀ A x, σ A x = τ A x)
    {e : Env σ} {e' : Env τ} (k : ∀ A x, e A x = (val G A).star (ofEq (h A x)) (e' A x))
    (h' : t.subst σ = t.subst τ) :
    F.ev σ e = (val G A).star (ofEq h') (F.ev τ e') := by
  obtain rfl : σ = τ := funext fun A => funext fun x => h A x
  obtain rfl : e = e' := funext fun A => funext fun x => (k A x).trans ((val G A).star_refl _)
  exact ((val G A).star_refl _).symm

theorem app_comp {f g h : Tm G Γ (.arr A B)} {a : Tm G Γ A} {c : Tm G Γ B} (p : Hom f g)
    (q : Hom g h) (r : Hom (.app h a) c) :
    p.app (.refl a) ⬝ (q.app (.refl a) ⬝ r) = (p ⬝ q).app (.refl a) ⬝ r := by
  rw [← assoc, ← app_trans, refl_trans]

theorem app_ofEq {s f f' : Tm G Γ (.arr A B)} {a : Tm G Γ A} (k : Hom s f) (h : f = f') :
    (k ⬝ ofEq h).app (.refl a) = k.app (.refl a) ⬝ ofEq (congrArg (Tm.app · a) h) := by
  subst h; simp

/-! ### Pairs, applications and abstractions of values -/

/-- Pair two values. -/
def pairVal {a : Tm G Γ A} {b : Tm G Γ B} (x : (val G A).El a) (y : (val G B).El b) :
    (val G (.prod A B)).El (.pair a b) :=
  ((val G A).star (.fstBeta a b) x, (val G B).star (.sndBeta a b) y)

theorem pair_star {a a' : Tm G Γ A} {b b' : Tm G Γ B} (p : Hom a a') (q : Hom b b')
    (x : (val G A).El a') (y : (val G B).El b') :
    pairVal ((val G A).star p x) ((val G B).star q y) =
      (val G (.prod A B)).star (p.pair q) (pairVal x y) := by
  refine Prod.ext ?_ ?_
  · refine ((val G A).star_star _ _ _).trans (Eq.trans ?_ ((val G A).star_star _ _ _).symm)
    exact congrArg ((val G A).star · _) (fstBeta_nat _ _).symm
  · refine ((val G B).star_star _ _ _).trans (Eq.trans ?_ ((val G B).star_star _ _ _).symm)
    exact congrArg ((val G B).star · _) (sndBeta_nat _ _).symm

/-- Apply a value at a function type in the same context. -/
def appVal {f : Tm G Γ (.arr A B)} {a : Tm G Γ A} (x : (val G (.arr A B)).El f)
    (d : (val G A).El a) : (val G B).El (.app f a) :=
  Val.Arr.fn x (fun _ y => y) (ofEq (Tm.ren_id f).symm) d

theorem app_star {f f' : Tm G Γ (.arr A B)} {a a' : Tm G Γ A} (p : Hom f f') (q : Hom a a')
    (x : (val G (.arr A B)).El f') (d : (val G A).El a') :
    appVal ((val G (.arr A B)).star p x) ((val G A).star q d) =
      (val G B).star (p.app q) (appVal x d) := by
  refine Eq.trans ?_ (Val.Arr.fn_star x _ _ _ _ _)
  refine congrArg (fun h => Val.Arr.fn x _ h _) ?_
  refine cancel_right (ofEq (Tm.ren_id _)) ?_
  rw [assoc, Hom.ren_id]
  simp [assoc]

theorem app_ren {f : Tm G Γ (.arr A B)} {a : Tm G Γ A} (x : (val G (.arr A B)).El f)
    (d : (val G A).El a) (δ : Ren Γ Δ) :
    (val G B).ren (appVal x d) δ =
      appVal ((val G (.arr A B)).ren x δ) ((val G A).ren d δ) := by
  refine (Val.Arr.fn_ren x _ _ _ _).trans ?_
  exact congrArg (fun h => Val.Arr.fn x δ h _) (by simp)

namespace Fund

/-- The interpretation of a variable: look it up in the environment. -/
def var (x : Var Γ A) : Fund (.var x : Tm G Γ A) where
  ev _ e := e _ x
  ev_act _ _ := rfl
  ev_ren _ _ _ := ((val G A).star_refl _).symm

/-- The interpretation of a vertex. -/
def vertex (v : G.Vertex) : Fund (.vertex v : Tm G Γ .base) where
  ev _ _ := (val G .base).reflect (.refl _)
  ev_act _ _ := ((val G .base).star_refl _).symm
  ev_ren _ _ _ := ((val G .base).reflect_ren _ _).trans ((val G .base).star_refl _).symm

/-- The interpretation of a first projection. -/
def fst {t : Tm G Γ (.prod A B)} (F : Fund t) : Fund t.fst where
  ev σ e := (F.ev σ e).1
  ev_act q e := congrArg Prod.fst (F.ev_act q e)
  ev_ren σ e δ := (congrArg Prod.fst (F.ev_ren σ e δ)).trans
    (congrArg ((val G A).star · _) (ofEq_fst _))

/-- The interpretation of a second projection. -/
def snd {t : Tm G Γ (.prod A B)} (F : Fund t) : Fund t.snd where
  ev σ e := (F.ev σ e).2
  ev_act q e := congrArg Prod.snd (F.ev_act q e)
  ev_ren σ e δ := (congrArg Prod.snd (F.ev_ren σ e δ)).trans
    (congrArg ((val G B).star · _) (ofEq_snd _))

/-- The interpretation of a pair. -/
def pair {a : Tm G Γ A} {b : Tm G Γ B} (F : Fund a) (F' : Fund b) : Fund (.pair a b) where
  ev σ e := pairVal (F.ev σ e) (F'.ev σ e)
  ev_act q e := by
    rw [F.ev_act, F'.ev_act]; exact pair_star _ _ _ _
  ev_ren σ e δ := by
    refine (show _ = pairVal ((val G A).ren (F.ev σ e) δ) ((val G B).ren (F'.ev σ e) δ) from
      Prod.ext ((val G A).star_ren _ _ _) ((val G B).star_ren _ _ _)).trans ?_
    rw [F.ev_ren, F'.ev_ren]
    refine (pair_star _ _ _ _).trans (congrArg ((val G (.prod A B)).star · _) ?_)
    exact ofEq_pair _ _

/-- The interpretation of an application. -/
def app {f : Tm G Γ (.arr A B)} {a : Tm G Γ A} (F : Fund f) (F' : Fund a) : Fund (.app f a) where
  ev σ e := appVal (F.ev σ e) (F'.ev σ e)
  ev_act q e := by
    rw [F.ev_act, F'.ev_act]; exact app_star _ _ _ _
  ev_ren σ e δ := by
    refine (app_ren _ _ δ).trans ?_
    rw [F.ev_ren, F'.ev_ren]
    exact (app_star _ _ _ _).trans (congrArg ((val G B).star · _) (ofEq_app _ _))

/-- The value of an abstraction: contract the redex, then use the body. -/
def lamFn {b : Tm G (A :: Γ) B} (F : Fund b) (σ : Sub G Γ Δ) (e : Env σ) :
    (val G (.arr A B)).El ((Tm.lam b).subst σ) where
  fn {Θ} ρ {a s} h d := (val G B).star (h.app (Hom.refl a) ⬝ betaS b σ ρ a)
    (F.ev ((σ.ren ρ).cons a) ((e.ren ρ).cons d))
  fn_star {Θ} ρ {a a' _ _} k h q d := by
    have he : (e.ren ρ).cons ((val G A).star q d) =
        fun C x => (val G C).star (homCons (σ.ren ρ) q C x) ((e.ren ρ).cons d C x) := by
      funext C x
      cases x with
      | zero => rfl
      | succ x => exact ((val G C).star_refl _).symm
    rw [he, F.ev_act, (val G B).star_star, (val G B).star_star]
    refine congrArg ((val G B).star · _) ?_
    rw [assoc, ← betaS_act, ← assoc, ← app_trans, ← assoc, ← app_trans]
    simp
  fn_ren {Θ Ξ} ρ δ {a _} h d := by
    refine ((val G B).star_ren _ _ _).trans ?_
    rw [F.ev_ren]
    have hs : ∀ C x, ((σ.ren ρ).cons a C x).ren δ =
        (σ.ren fun D y => δ D (ρ D y)).cons (a.ren δ) C x := by
      intro C x
      cases x with
      | zero => rfl
      | succ x => exact Tm.ren_ren _ _ _
    have hs' := congrArg b.subst (funext fun C => funext fun x => hs C x)
    rw [F.ev_congr hs (e' := (e.ren fun D y => δ D (ρ D y)).cons ((val G A).ren d δ)) (fun C x => by
      cases x with
      | zero => exact ((val G A).star_refl _).symm
      | succ x => exact (val G _).ren_ren _ _ _) hs']
    refine ((val G B).star_star _ _ _).trans (((val G B).star_star _ _ _).trans ?_)
    refine congrArg ((val G B).star · _) ?_
    rw [ren_trans, assoc, assoc, ofEq_trans, betaS_ren _ _ _ _ _ (Tm.ren_ren _ _ _)]
    exact (congrArg (Hom.trans · _) (Hom.app_ren h (.refl a) δ)).trans (app_comp _ _ _)

theorem lamFn_star {b : Tm G (A :: Γ) B} {Γ' : Ctx} {b₁ : Tm G (A :: Γ') B}
    (F : Fund b) (F₁ : Fund b₁) {σ : Sub G Γ Δ} {σ₁ : Sub G Γ' Δ} (e : Env σ) (e₁ : Env σ₁)
    (p : Hom ((Tm.lam b).subst σ) ((Tm.lam b₁).subst σ₁))
    (q : ∀ {Θ : Ctx} (ρ : Ren Δ Θ) (a : Tm G Θ A),
      Hom (b.subst ((σ.ren ρ).cons a)) (b₁.subst ((σ₁.ren ρ).cons a)))
    (h : ∀ {Θ : Ctx} (ρ : Ren Δ Θ) (a : Tm G Θ A),
      (p.ren ρ).app (.refl a) ⬝ betaS b₁ σ₁ ρ a = betaS b σ ρ a ⬝ q ρ a)
    (k : ∀ {Θ : Ctx} (ρ : Ren Δ Θ) {a : Tm G Θ A} (d : (val G A).El a),
      F.ev ((σ.ren ρ).cons a) ((e.ren ρ).cons d) =
        (val G B).star (q ρ a) (F₁.ev ((σ₁.ren ρ).cons a) ((e₁.ren ρ).cons d))) :
    F.lamFn σ e = (val G (.arr A B)).star p (F₁.lamFn σ₁ e₁) :=
  Val.Arr.ext fun {Θ} ρ {a s} l d => by
    refine (congrArg _ (k ρ d)).trans (((val G B).star_star _ _ _).trans ?_)
    refine congrArg ((val G B).star · _) ?_
    rw [assoc, ← h]
    exact app_comp _ _ _

/-- `lamFn_star` along equalities of points. -/
theorem lamFn_ofEq {b : Tm G (A :: Γ) B} {Γ' : Ctx} {b₁ : Tm G (A :: Γ') B}
    (F : Fund b) (F₁ : Fund b₁) {σ : Sub G Γ Δ} {σ₁ : Sub G Γ' Δ} (e : Env σ) (e₁ : Env σ₁)
    (p : (Tm.lam b).subst σ = (Tm.lam b₁).subst σ₁)
    (q : ∀ {Θ : Ctx} (ρ : Ren Δ Θ) (a : Tm G Θ A),
      b.subst ((σ.ren ρ).cons a) = b₁.subst ((σ₁.ren ρ).cons a))
    (k : ∀ {Θ : Ctx} (ρ : Ren Δ Θ) {a : Tm G Θ A} (d : (val G A).El a),
      F.ev ((σ.ren ρ).cons a) ((e.ren ρ).cons d) =
        (val G B).star (ofEq (q ρ a)) (F₁.ev ((σ₁.ren ρ).cons a) ((e₁.ren ρ).cons d))) :
    F.lamFn σ e = (val G (.arr A B)).star (ofEq p) (F₁.lamFn σ₁ e₁) := by
  refine F.lamFn_star F₁ e e₁ _ (fun ρ a => ofEq (q ρ a)) (fun ρ a => ?_) k
  rw [ofEq_ren, ofEq_app_refl]
  refine (mk_over (congrArg (fun f => Tm.app (f.ren ρ) a) p) (q ρ a)
    (heq_beta ?_ rfl (q ρ a) _ _)).symm
  exact congrArg (Tm.ren · ρ.lift) (by injection p)

/-- The interpretation of an abstraction. -/
def lam {b : Tm G (A :: Γ) B} (F : Fund b) : Fund (.lam b) where
  ev := F.lamFn
  ev_act {_ σ τ} q e := by
    refine F.lamFn_star F _ e _ (fun ρ a => b.actH (homUnder q ρ a)) (betaS_env b q) ?_
    intro Θ ρ a d
    refine Eq.trans (congrArg _ ?_) (F.ev_act (homUnder q ρ a) ((e.ren ρ).cons d))
    funext C x
    cases x with
    | zero => exact ((val G A).star_refl _).symm
    | succ x => exact (val G _).star_ren _ _ _
  ev_ren {Θ Ξ} σ e δ := by
    refine Val.Arr.ext fun {Ω} ρ {a s} l d => ?_
    have hs : ∀ C x, (σ.ren fun D y => ρ D (δ D y)).cons a C x = ((σ.ren δ).ren ρ).cons a C x := by
      intro C x
      cases x with
      | zero => rfl
      | succ x => exact (Tm.ren_ren _ _ _).symm
    have hs' := congrArg b.subst (funext fun C => funext fun x => hs C x)
    have k := F.ev_congr hs (e := (e.ren fun D y => ρ D (δ D y)).cons d)
      (e' := ((e.ren δ).ren ρ).cons d) (fun C x => by
        cases x with
        | zero => exact ((val G A).star_refl _).symm
        | succ x =>
            refine Eq.trans ?_ (congrArg _ ((val G _).ren_ren _ _ _).symm)
            exact ((val G _).star_ofEq _ _ _ |>.trans ((val G _).star_refl _)).symm) hs'
    refine (congrArg _ k).trans (((val G B).star_star _ _ _).trans ?_)
    refine congrArg ((val G B).star · _) ?_
    have h : betaS b σ (fun D y => ρ D (δ D y)) a ⬝ ofEq hs' =
        (ofEq ((Tm.ren_ren _ δ ρ).symm.trans (congrArg (Tm.ren · ρ)
          (Tm.ren_subst (.lam b) σ δ)))).app (.refl a) ⬝ betaS b (σ.ren δ) ρ a := by
      rw [ofEq_app_refl]
      refine mk_over (congrArg (Tm.app · a) ((Tm.ren_ren _ δ ρ).symm.trans
        (congrArg (Tm.ren · ρ) (Tm.ren_subst (.lam b) σ δ)))) hs' (heq_beta ?_ rfl hs' _ _)
      rw [← Ren.lift_comp, ← Tm.ren_ren, ← Sub.ren_lift, ← Tm.ren_subst]
    rw [assoc, h, ofEq_ren]
    refine (app_comp _ _ _).trans ?_
    rw [assoc, ofEq_trans]

end Fund

/-- **Fundamental lemma.** Every point term has an interpretation. -/
def fund : {Γ : Ctx} → {A : Ty} → (t : Tm G Γ A) → Fund t
  | _, _, .var x => .var x
  | _, _, .vertex v => .vertex v
  | _, _, .pair a b => (fund a).pair (fund b)
  | _, _, .fst a => (fund a).fst
  | _, _, .snd a => (fund a).snd
  | _, _, .lam b => (fund b).lam
  | _, _, .app f a => (fund f).app (fund a)

/-! ### The interpretation and substitution -/

theorem fund_ren (t : Tm G Γ A) : ∀ {Δ Θ : Ctx} (ρ : Ren Γ Δ) (σ : Sub G Δ Θ) (e : Env σ),
    (fund (t.ren ρ)).ev σ e = (val G A).star (ofEq (t.subst_ren ρ σ))
      ((fund t).ev (fun C x => σ C (ρ C x)) fun C x => e C (ρ C x)) := by
  induction t with
  | var x => exact fun ρ σ e => ((val G _).star_refl _).symm
  | vertex v => exact fun ρ σ e => ((val G _).star_refl _).symm
  | pair a b ih ih' =>
      intro Δ Θ ρ σ e
      refine (_root_.congr (congrArg pairVal (ih ρ σ e)) (ih' ρ σ e)).trans
        ((pair_star _ _ _ _).trans ?_)
      exact congrArg ((val G _).star · _) (ofEq_pair _ _)
  | fst a ih =>
      exact fun ρ σ e => (congrArg Prod.fst (ih ρ σ e)).trans
        (congrArg ((val G _).star · _) (ofEq_fst _))
  | snd a ih =>
      exact fun ρ σ e => (congrArg Prod.snd (ih ρ σ e)).trans
        (congrArg ((val G _).star · _) (ofEq_snd _))
  | app f a ih ih' =>
      intro Δ Θ ρ σ e
      refine (_root_.congr (congrArg appVal (ih ρ σ e)) (ih' ρ σ e)).trans
        ((app_star _ _ _ _).trans ?_)
      exact congrArg ((val G _).star · _) (ofEq_app _ _)
  | @lam Γ A B b ih =>
      intro Δ Θ ρ σ e
      have hs : ∀ {Ξ : Ctx} (δ : Ren Θ Ξ) (a : Tm G Ξ A) C x,
          (σ.ren δ).cons a C (ρ.lift C x) =
            (Sub.ren (fun C x => σ C (ρ C x)) δ).cons a C x := by
        intro Ξ δ a C x; cases x <;> rfl
      refine (fund (b.ren ρ.lift)).lamFn_ofEq (fund b) e _ (Tm.subst_ren (.lam b) ρ σ)
        (fun δ a => (b.subst_ren ρ.lift _).trans
          (congrArg b.subst (funext fun C => funext fun x => hs δ a C x))) ?_
      intro Ξ δ a d
      refine (ih ρ.lift _ _).trans ?_
      rw [(fund b).ev_congr (hs δ a) (e' := Env.cons (Env.ren (fun C x => e C (ρ C x)) δ) d)
        (fun C x => by cases x <;> exact ((val G _).star_refl _).symm)
        (congrArg b.subst (funext fun C => funext fun x => hs δ a C x))]
      rw [(val G B).star_star, ofEq_trans]

theorem fund_subst (t : Tm G Γ A) : ∀ {Δ Θ : Ctx} (τ : Sub G Γ Δ) (σ : Sub G Δ Θ) (e : Env σ),
    (fund (t.subst τ)).ev σ e = (val G A).star (ofEq (t.subst_subst τ σ))
      ((fund t).ev (fun C x => (τ C x).subst σ) fun C x => (fund (τ C x)).ev σ e) := by
  induction t with
  | var x => exact fun τ σ e => ((val G _).star_refl _).symm
  | vertex v => exact fun τ σ e => ((val G _).star_refl _).symm
  | pair a b ih ih' =>
      intro Δ Θ τ σ e
      refine (_root_.congr (congrArg pairVal (ih τ σ e)) (ih' τ σ e)).trans
        ((pair_star _ _ _ _).trans ?_)
      exact congrArg ((val G _).star · _) (ofEq_pair _ _)
  | fst a ih =>
      exact fun τ σ e => (congrArg Prod.fst (ih τ σ e)).trans
        (congrArg ((val G _).star · _) (ofEq_fst _))
  | snd a ih =>
      exact fun τ σ e => (congrArg Prod.snd (ih τ σ e)).trans
        (congrArg ((val G _).star · _) (ofEq_snd _))
  | app f a ih ih' =>
      intro Δ Θ τ σ e
      refine (_root_.congr (congrArg appVal (ih τ σ e)) (ih' τ σ e)).trans
        ((app_star _ _ _ _).trans ?_)
      exact congrArg ((val G _).star · _) (ofEq_app _ _)
  | @lam Γ A B b ih =>
      intro Δ Θ τ σ e
      have hs : ∀ {Ξ : Ctx} (δ : Ren Θ Ξ) (a : Tm G Ξ A) C x,
          (τ.lift C x).subst ((σ.ren δ).cons a) =
            (Sub.ren (fun C x => (τ C x).subst σ) δ).cons a C x := by
        intro Ξ δ a C x
        cases x with
        | zero => rfl
        | succ x => exact (Tm.subst_ren _ _ _).trans (Tm.ren_subst _ _ _).symm
      refine (fund (b.subst τ.lift)).lamFn_ofEq (fund b) e _ (Tm.subst_subst (.lam b) τ σ)
        (fun δ a => (b.subst_subst τ.lift _).trans
          (congrArg b.subst (funext fun C => funext fun x => hs δ a C x))) ?_
      intro Ξ δ a d
      refine (ih τ.lift _ _).trans ?_
      rw [(fund b).ev_congr (hs δ a)
        (e' := Env.cons (Env.ren (fun C x => (fund (τ C x)).ev σ e) δ) d) (fun C x => by
          cases x with
          | zero => exact ((val G _).star_refl _).symm
          | succ x =>
              refine (fund_ren (τ C x) wk _ _).trans ?_
              refine Eq.trans ?_ (congrArg _ ((fund (τ C x)).ev_ren σ e δ).symm)
              exact ((val G C).star_ofEq _ _ _).symm)
        (congrArg b.subst (funext fun C => funext fun x => hs δ a C x))]
      rw [(val G B).star_star, ofEq_trans]

/-! ### The interpretation and computations -/

/-- An eta step, applied to an argument and contracted, is an equality of points. -/
theorem eta_betaS (f : Tm G Γ (.arr A B)) (σ : Sub G Γ Δ) (ρ : Ren Δ Θ) (a : Tm G Θ A)
    (h : .app ((f.subst σ).ren ρ) a =
      (Tm.app (f.ren wk) (.var .zero)).subst ((σ.ren ρ).cons a)) :
    ((mk ((PathTm.eta f rfl).subst σ)).ren ρ).app (.refl a) ⬝
      betaS (.app (f.ren wk) (.var .zero)) σ ρ a = ofEq h := by
  have e : (Tm.app (((f.subst σ).ren ρ).ren wk) (.var .zero) : Tm G (A :: Θ) B) =
      ((Tm.app (f.ren wk) (.var .zero)).subst σ.lift).ren ρ.lift := by
    refine congrArg (Tm.app · _) ?_
    simp only [Tm.ren_subst, Tm.subst_ren, Tm.ren_ren]
    refine congrArg f.subst (funext fun C => funext fun x => ?_)
    exact (Tm.ren_ren (σ C x) (wk (B := A)) (ρ.lift (B := A))).symm
  have h₁ : (mk ((PathTm.eta f rfl).subst σ)).ren ρ =
      eta ((f.subst σ).ren ρ) rfl ⬝ ofEq (congrArg Tm.lam e) := (eta_ofEq _ _ _).symm
  have k := congrArg (Tm.app · a) (Tm.subst_wk_inst ((f.subst σ).ren ρ) a).symm
  have h₂ : beta (.app (((f.subst σ).ren ρ).ren wk) (.var .zero)) a k ⬝ ofEq h =
      (ofEq (congrArg Tm.lam e)).app (.refl a) ⬝
        betaS (.app (f.ren wk) (.var .zero)) σ ρ a := by
    rw [ofEq_app_refl]
    exact mk_over (congrArg (fun b => Tm.app (.lam b) a) e) h (heq_beta e rfl h _ _)
  rw [h₁]
  refine (app_comp _ _ _).symm.trans ((congrArg (Hom.trans _) h₂.symm).trans ?_)
  refine (assoc _ _ _).symm.trans ?_
  exact (congrArg (Hom.trans · _) (app_triangle _ a k)).trans (refl_trans _)

/-- **Computations act trivially.**  The value of `a` is the value of `b`, moved
along any computation from `a` to `b`. -/
theorem fund_comp {a b : Tm G Γ A} (p : PathTm a b) : p.IsComp →
    ∀ {Δ : Ctx} (σ : Sub G Γ Δ) (e : Env σ),
      (fund a).ev σ e = (val G A).star (mk (p.subst σ)) ((fund b).ev σ e) := by
  induction p with
  | edge e => exact False.elim
  | refl a => exact fun _ _ σ e => ((val G _).star_refl _).symm
  | fstBeta a b => exact fun _ _ σ e => rfl
  | sndBeta a b => exact fun _ _ σ e => rfl
  | pairEta a =>
      intro _ Δ σ e
      refine Prod.ext ?_ ?_
      · refine Eq.trans ?_ ((val G _).star_star _ _ _).symm
        refine ((val G _).star_refl _).symm.trans (congrArg ((val G _).star · _) ?_)
        exact (fst_triangle _).symm
      · refine Eq.trans ?_ ((val G _).star_star _ _ _).symm
        refine ((val G _).star_refl _).symm.trans (congrArg ((val G _).star · _) ?_)
        exact (snd_triangle _).symm
  | @beta Γ A B b a c h =>
      intro _ Δ σ e
      subst h
      have hs : ∀ C x, (σ.ren fun _ y => y).cons (a.subst σ) C x = (inst a C x).subst σ := by
        intro C x
        cases x with
        | zero => rfl
        | succ x => exact Tm.ren_id _
      have hs' := congrArg b.subst (funext fun C => funext fun x => hs C x)
      have k := (fund b).ev_congr hs (e := (e.ren fun _ y => y).cons ((fund a).ev σ e))
        (e' := fun C x => (fund (inst a C x)).ev σ e) (fun C x => by
          cases x with
          | zero => exact ((val G _).star_refl _).symm
          | succ x => exact (val G _).ren_id _) hs'
      refine (congrArg _ k).trans (((val G B).star_star _ _ _).trans ?_)
      refine Eq.trans ?_ (congrArg _ (fund_subst b (inst a) σ e).symm)
      refine Eq.trans ?_ ((val G B).star_star _ _ _).symm
      refine congrArg ((val G B).star · _) ?_
      rw [ofEq_app_refl, assoc]
      have m : betaS b σ (fun _ y => y) (a.subst σ) ⬝ ofEq (hs'.trans (b.subst_subst _ _).symm) =
          ofEq (congrArg (Tm.app · _) (Tm.ren_id _)) ⬝
            mk ((PathTm.beta b a rfl).subst σ) :=
        mk_over _ _ (heq_beta (by injection Tm.ren_id ((Tm.lam b).subst σ)) rfl
          (hs'.trans (b.subst_subst _ _).symm) _ _)
      have m' := congrArg (fun h => ofEq (congrArg (Tm.app · (a.subst σ))
        (Tm.ren_id ((Tm.lam b).subst σ)).symm) ⬝ (h ⬝ ofEq (b.subst_subst (inst a) σ))) m
      simp only [assoc, ofEq_trans, ofEq_trans_assoc, ofEq_rfl, refl_trans] at m' ⊢
      exact m'
  | @eta Γ A B f c h =>
      intro _ Δ σ e
      subst h
      refine Val.Arr.ext fun {Θ} ρ {a s} k d => ?_
      let X : Val.Arr (val G A) (val G B) (f.subst σ) := (fund f).ev σ e
      have hh : (f.ren wk).subst ((σ.ren ρ).cons a) = (f.subst σ).ren ρ :=
        (Tm.subst_ren _ _ _).trans (Tm.ren_subst _ _ _).symm
      have h₁ : (fund (f.ren wk)).ev ((σ.ren ρ).cons a) ((e.ren ρ).cons d) =
          (val G (.arr A B)).star (ofEq hh) ((val G (.arr A B)).ren X ρ) := by
        refine (fund_ren f wk _ _).trans ?_
        refine Eq.trans ?_ (congrArg _ ((fund f).ev_ren σ e ρ).symm)
        exact ((val G _).star_ofEq _ _ _).symm
      have h₂ : (fund (Tm.app (f.ren wk) (.var .zero))).ev ((σ.ren ρ).cons a)
          ((e.ren ρ).cons d) = X.fn ρ (ofEq hh) d := by
        refine (congrArg (fun Y => appVal Y d) h₁).trans ?_
        exact congrArg (fun h => X.fn ρ h d) (by simp)
      have h₃ : X.fn ρ k d = (val G B).star ((k ⬝ ofEq hh.symm).app (.refl a))
          (X.fn ρ (ofEq hh) d) := by
        rw [← X.fn_left, assoc, ofEq_trans, ofEq_rfl, trans_refl]
      refine h₃.trans ((congrArg _ h₂.symm).trans (congrArg ((val G B).star · _) ?_))
      refine Eq.trans ?_ (app_comp _ _ _)
      refine Eq.trans ?_ (congrArg (Hom.trans _)
        (eta_betaS f σ ρ a (congrArg (Tm.app · a) hh.symm)).symm)
      exact app_ofEq k hh.symm
  | symm p ih =>
      intro h Δ σ e
      rw [ih h σ e, (val G _).star_star]
      exact ((val G _).star_refl _).symm.trans
        (congrArg ((val G _).star · _) (symm_trans (mk (p.subst σ))).symm)
  | trans p q ih ih' =>
      intro h Δ σ e
      rw [ih h.1 σ e, ih' h.2 σ e, (val G _).star_star]
      rfl
  | pair p q ih ih' =>
      intro h Δ σ e
      exact (_root_.congr (congrArg pairVal (ih h.1 σ e)) (ih' h.2 σ e)).trans
        (pair_star _ _ _ _)
  | fst p ih => exact fun h _ σ e => congrArg Prod.fst (ih h σ e)
  | snd p ih => exact fun h _ σ e => congrArg Prod.snd (ih h σ e)
  | app p q ih ih' =>
      intro h Δ σ e
      exact (_root_.congr (congrArg appVal (ih h.1 σ e)) (ih' h.2 σ e)).trans (app_star _ _ _ _)
  | @lam Γ A B b b' p ih =>
      intro h Δ σ e
      exact (fund b).lamFn_star (fund b') e e (mk (p.lam.subst σ))
        (fun ρ a => mk (p.subst ((σ.ren ρ).cons a))) (fun ρ a => betaS_nat p σ ρ a)
        fun ρ a d => ih h _ _

/-- **Coherence.**  Any two computations between the same points are equal, in
every context and at every type. -/
theorem PathEq.coherence {a b : Tm G Γ A} (h h' : Comp a b) : PathEq h.1 h'.1 := by
  let σ : Sub G Γ Γ := fun _ x => .var x
  let e : Env σ := fun A x => (val G A).reflect (.refl _)
  have k := (fund_comp h.1 h.2 σ e).symm.trans (fund_comp h'.1 h'.2 σ e)
  have k := ((val G A).quote_star _ _).symm.trans
    ((congrArg (val G A).quote k).trans ((val G A).quote_star _ _))
  injection k with _ k
  exact PathEq.of_heq (Tm.subst_var a) (Tm.subst_var b) h.1.subst_var h'.1.subst_var
    (Hom.exact (cancel_right _ k))

/-- Coherence as a library `Path` between classes of path terms.  Path terms
that use an edge need not satisfy this (`not_total` in `Faithful.lean`). -/
noncomputable def coherencePath {a b : Tm G Γ A} (h h' : Comp a b) :
    Path (Hom.mk h.1) (Hom.mk h'.1) :=
  Path.stepChain (Hom.sound (PathEq.coherence h h'))

end ComputationalPaths.TypedPath
