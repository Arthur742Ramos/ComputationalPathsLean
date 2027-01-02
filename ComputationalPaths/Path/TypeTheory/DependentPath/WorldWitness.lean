/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Collapsed

/-!
# Witnesses in all worlds

A *witness* of a point `u` of the base in a world `Δ` is a vertex `v` with a path from `u` to
`v` in `Δ`.  Two witnesses count as the same if a base path accounts for the difference.  A
witness of a pair is a pair of witnesses.  **A witness of a function `f` in `Δ` sends some
witnesses of `a`, in any world over `Δ`, to witnesses of `f a`**, and it commutes with maps
of worlds.  It is a partial function: `WitnessTerm.lean` asks for values at the witnesses
that are the right ones for the type of `a`, and two functions with the same values have the
same witness only if there are no values elsewhere.  A witness of a point `u` of the universe is a
set of elements of `el u` in all worlds over `Δ`, the *right* ones.  Identity types, families
and the elements of a code carry no data.

The proof is constructive, so it cannot use that zero and one are not connected
(`Collapsed.lean`).  If they were, a number would have a path to every numeral.  So a witness of a
number is the set of numerals `numSet k`, which has only `k` unless the calculus is `Collapsed`.  In
the same way a class of paths, and the right elements of a code, count everything in a collapsed
calculus.  With this, a type with a code has at most one right witness for each of its points.

* `Form`, `form`: the form of a type, with its base types, universes, pairs and functions.
* `Val s Δ`: the raw data of a witness, and `res θ`: its restriction along a map of worlds.
  Restriction is strictly functorial, because substitution is.
* `Good s u x`: `x` is a witness of `u`.
* `Lifts s`: a witness at `(a, refl a)` comes from exactly one witness over `Δ.path a`.  This
  is path induction for witnesses.  `Lifts.at_inj` and `Lifts.at_surj` give the same at every
  `(b, p)`.

`WitnessLift.lean` proves `Lifts s` for every form.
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

/-! ## Forms and data -/

/-- The form of a type. -/
inductive Form where
  /-- The base type. -/
  | leaf
  /-- A pair type. -/
  | pair (s t : Form)
  /-- A function type. -/
  | fn (s t : Form)
  /-- The universe. -/
  | univ
  /-- The natural numbers. -/
  | nat
  /-- A type without data: a family, an identity type or the elements of a code. -/
  | none

/-- The form of a type. -/
def form : {k : Kind} → Exp S k → Form
  | _, .base => .leaf
  | _, .sig A B => .pair (form A) (form B)
  | _, .pi A B => .fn (form A) (form B)
  | _, .univ => .univ
  | _, .nat => .nat
  | _, _ => .none

@[simp] theorem form_subst {k : Kind} (t : Exp S k) : ∀ σ : Nat → Tm S,
    form (t.subst σ) = form t := by
  induction t <;> intro σ <;> simp_all only [Exp.subst, form]

@[simp] theorem form_ren {k : Kind} (t : Exp S k) (ρ : Nat → Nat) : form (t.ren ρ) = form t := by
  rw [Exp.ren_eq_subst, form_subst]

/-- The data of a witness of the form `s` in the world `Δ`.  For the base type it is a set of
vertices with paths, in every world over `Δ`. -/
def Val : Form → LiveWorld S R → Type u
  | .leaf, Δ => ∀ Δ', Hom Δ' Δ → G.Vertex → Tm S → Prop
  | .pair s t, Δ => Val s Δ × Val t Δ
  | .fn s t, Δ => ∀ Δ', Hom Δ' Δ → Tm S → Val s Δ' → Val t Δ' → Prop
  | .univ, Δ => ∀ Δ', Hom Δ' Δ → Tm S → Prop
  | .nat, _ => ULift (Nat → Prop)
  | .none, _ => PUnit

/-- Restriction along a map of worlds. -/
def res : {s : Form} → {Δ Δ' : LiveWorld S R} → Hom Δ' Δ → Val s Δ → Val s Δ'
  | .leaf, _, _, θ, c => fun Δ'' ρ => c Δ'' (θ.comp ρ)
  | .pair _ _, _, _, θ, x => (res θ x.1, res θ x.2)
  | .fn _ _, _, _, θ, φ => fun Δ'' ρ => φ Δ'' (θ.comp ρ)
  | .univ, _, _, θ, P => fun Δ'' ρ => P Δ'' (θ.comp ρ)
  | .nat, _, _, _, n => n
  | .none, _, _, _, x => x

variable {s t : Form} {Δ Δ₁ Δ₂ : LiveWorld S R}

theorem res_id : ∀ {s : Form} (x : Val s Δ), res (.id Δ.toWorld) x = x
  | .leaf, _ => rfl
  | .pair _ _, x => Prod.ext (res_id x.1) (res_id x.2)
  | .fn _ _, _ => rfl
  | .univ, _ => rfl
  | .nat, _ => rfl
  | .none, _ => rfl

theorem res_res : ∀ {s : Form} (θ : Hom Δ₁ Δ) (ρ : Hom Δ₂ Δ₁) (x : Val s Δ),
    res ρ (res θ x) = res (θ.comp ρ) x
  | .leaf, θ, ρ, c => funext fun Δ' => funext fun τ => congrArg (c Δ') (Hom.assoc θ ρ τ).symm
  | .pair _ _, θ, ρ, x => Prod.ext (res_res θ ρ x.1) (res_res θ ρ x.2)
  | .fn _ _, θ, ρ, φ => funext fun Δ' => funext fun τ => congrArg (φ Δ') (Hom.assoc θ ρ τ).symm
  | .univ, θ, ρ, P => funext fun Δ' => funext fun τ => congrArg (P Δ') (Hom.assoc θ ρ τ).symm
  | .nat, _, _, _ => rfl
  | .none, _, _, _ => rfl

/-! ## Witnesses -/

/-- All witnesses that come from the vertex `v` and the path `p` by base paths.  In a collapsed
calculus this is everything. -/
def cls (Δ : LiveWorld S R) (u : Tm S) (v : G.Vertex) (p : Tm S) : Val .leaf Δ :=
  fun Δ' ρ v' p' => (∃ r : BasePath G v v',
    Connected R Δ'.ctx (.id .base (u.subst ρ.sub) (.vertex v')) p'
      (Tm.trans .base (u.subst ρ.sub) (.vertex v) (.vertex v') (p.subst ρ.sub) (quote S r))) ∨
    Collapsed S R

/-- In a collapsed calculus there is only one class. -/
theorem Collapsed.cls_eq (hc : Collapsed S R) (u u' : Tm S) (v v' : G.Vertex) (p p' : Tm S) :
    cls Δ u v p = cls (R := R) Δ u' v' p' := by
  funext Δ' ρ w q
  exact propext ⟨fun _ => .inr hc, fun _ => .inr hc⟩

theorem res_cls (θ : Hom Δ₁ Δ) (u : Tm S) (v : G.Vertex) (p : Tm S) :
    res θ (cls Δ u v p) = cls Δ₁ (u.subst θ.sub) v (p.subst θ.sub) := by
  funext Δ' ρ v' p'
  simp only [res, cls, Hom.subst_comp]

/-- The numerals that stand for `k`: only `k`, or all of them in a collapsed calculus. -/
def numSet (S : Families.{u} G) (R : Relations G) (k : Nat) : Nat → Prop :=
  fun j => j = k ∨ Collapsed S R

theorem numSet_eq_iff {m n : Nat} : numSet S R m = numSet S R n ↔ m = n ∨ Collapsed S R := by
  constructor
  · intro h
    have : numSet S R n m := h ▸ .inl rfl
    exact this
  · rintro (rfl | hc)
    · rfl
    · exact funext fun _ => propext ⟨fun _ => .inr hc, fun _ => .inr hc⟩

/-- `x` is a witness of `u` in the world `Δ`.  A witness `φ` of a function `f` is a relation
between arguments and values: `φ ρ a x y` says that `φ` sends the witness `x` of `a` to the
witness `y` of `f a`.  It is a partial function, it commutes with maps of worlds, and if it
has a value at the start of a path then it has a value along the path.  The elements that a
witness of a point of the universe counts as right move in the same two ways, and in a collapsed
calculus they are all right. -/
def Good : (s : Form) → {Δ : LiveWorld S R} → Tm S → Val s Δ → Prop
  | .leaf, Δ, u, c => ∃ v p, Δ.Has p (.id .base u (.vertex v)) ∧ c = cls Δ u v p
  | .pair s t, _, u, x => Good s (.fst u) x.1 ∧ Good t (.snd u) x.2
  | .fn s t, Δ, f, φ =>
      (∀ Δ' (ρ : Hom Δ' Δ) a x y, φ Δ' ρ a x y →
        ((∃ T, Δ'.Has (.app (f.subst ρ.sub) a) T) ∧ Good s a x ∧
          Good t (.app (f.subst ρ.sub) a) y) ∧
        ∀ Δ'' (θ : Hom Δ'' Δ'), φ Δ'' (ρ.comp θ) (a.subst θ.sub) (res θ x) (res θ y)) ∧
      (∀ Δ' (ρ : Hom Δ' Δ) a x y y', φ Δ' ρ a x y → φ Δ' ρ a x y' → y = y') ∧
      ∀ Δ' A c (h : Δ'.Has c A) (ρ : Hom (Δ'.path h) Δ) a x y,
        (∃ T, (Δ'.path h).Has (.app (f.subst ρ.sub) a) T) → Good s a x →
        φ Δ' (ρ.comp (Hom.base h)) (a.subst (Hom.base h).sub) (res (Hom.base h) x) y →
          ∃ y', φ (Δ'.path h) ρ a x y'
  | .univ, Δ, a, P =>
      (∀ Δ' (ρ : Hom Δ' Δ) t, P Δ' ρ t →
        Δ'.Has t (.el (a.subst ρ.sub)) ∧ ∀ Δ'' (θ : Hom Δ'' Δ'), P Δ'' (ρ.comp θ) (t.subst θ.sub)) ∧
      (∀ Δ' A c (h : Δ'.Has c A) (ρ : Hom (Δ'.path h) Δ) t,
        (Δ'.path h).Has t (.el (a.subst ρ.sub)) →
        P Δ' (ρ.comp (Hom.base h)) (t.subst (Hom.base h).sub) → P (Δ'.path h) ρ t) ∧
      (Collapsed S R → ∀ Δ' (ρ : Hom Δ' Δ) t, Δ'.Has t (.el (a.subst ρ.sub)) → P Δ' ρ t)
  | .nat, Δ, u, n => ∃ k, Connected R Δ.ctx .nat u (numeral S k) ∧ n = ⟨numSet S R k⟩
  | .none, _, _, _ => True

theorem Good.res : ∀ {s : Form} {Δ Δ₁ : LiveWorld S R} {u : Tm S} {x : Val s Δ}, Good s u x →
    ∀ θ : Hom Δ₁ Δ, Good s (u.subst θ.sub) (DependentPath.res θ x)
  | .leaf, _, _, _, _, ⟨v, p, hp, e⟩, θ => ⟨v, _, hp.sub θ, e ▸ res_cls θ _ v p⟩
  | .pair _ _, _, _, _, _, h, θ => ⟨h.1.res θ, h.2.res θ⟩
  | .fn _ _, _, _, _, _, h, θ => by
      refine ⟨fun Δ' ρ a x y H => ?_, fun Δ' ρ => h.2.1 Δ' (θ.comp ρ),
        fun Δ' A c h' ρ a x y ha hx H => ?_⟩
      · have := h.1 Δ' (θ.comp ρ) a x y H
        rw [Hom.subst_comp] at this
        refine ⟨this.1, fun Δ'' τ => ?_⟩
        have := this.2 Δ'' τ
        rwa [Hom.assoc] at this
      · rw [← Hom.subst_comp] at ha
        refine h.2.2 Δ' A c h' (θ.comp ρ) a x y ha hx ?_
        rw [Hom.assoc]; exact H
  | .univ, _, _, _, _, h, θ => by
      refine ⟨fun Δ' ρ t H => ?_, fun Δ' A c h' ρ t ht H => ?_, fun hc Δ' ρ t ht => ?_⟩
      · have := h.1 Δ' (θ.comp ρ) t H
        rw [Hom.subst_comp] at this
        refine ⟨this.1, fun Δ'' τ => ?_⟩
        have := this.2 Δ'' τ
        rwa [Hom.assoc] at this
      · rw [← Hom.subst_comp] at ht
        refine h.2.1 Δ' A c h' (θ.comp ρ) t ht ?_
        rw [Hom.assoc]; exact H
      · rw [← Hom.subst_comp] at ht
        exact h.2.2 hc Δ' (θ.comp ρ) t ht
  | .nat, _, _, _, _, ⟨k, h, e⟩, θ => by
      have := h.sub θ
      rw [numeral_subst] at this
      exact ⟨k, this, e⟩
  | .none, _, _, _, _, _, _ => trivial

/-- The witnesses that come from two paths are the same if a base path accounts for the
difference. -/
theorem cls_eq {u p p' : Tm S} {v v' : G.Vertex} (hp : Δ.Has p (.id .base u (.vertex v)))
    (r : BasePath G v v') (e : Connected R Δ.ctx (.id .base u (.vertex v')) p'
      (Tm.trans .base u (.vertex v) (.vertex v') p (quote S r))) :
    cls Δ u v p = cls Δ u v' p' := by
  have hb := Derivable.base (S := S) Δ.ok
  funext Δ' ρ w q
  have e := e.sub ρ
  have hp := hp.sub ρ
  simp only [Exp.subst, Tm.trans_subst, quote_subst] at e hp
  have hb := Derivable.base (S := S) Δ'.ok
  have hu := hp.regular.2.id_inv.2.1
  have hv := fun v => Derivable.vertex (R := R) (S := S) v Δ'.ok
  have hq := fun {v w} (r : BasePath G v w) => Derivable.quote (S := S) (R := R) Δ'.ok r
  have tr := fun {w} {q q' : Tm S} (r : BasePath G v' w)
      (e : Connected R Δ'.ctx (.id .base (u.subst ρ.sub) (.vertex v')) q q') =>
    Connected.trans_congr Δ'.ok hb hu (hv v') (hv w) e.has.1 e.has.2 (hq r) (hq r) e
      (.rfl (hq r).regular.2 (hq r))
  refine propext (or_congr_left ⟨fun ⟨s, h⟩ => ⟨.trans (.symm r) s, ?_⟩,
    fun ⟨s, h⟩ => ⟨.trans r s, ?_⟩⟩)
  · refine h.then (Connected.flip (Connected.then (tr (.trans (.symm r) s) e) ?_))
    refine (Connected.assoc Δ'.ok hb hu (hv v) (hv v') (hv w) hp (hq r)
      (hq (.trans (.symm r) s))).then ?_
    refine .trans_congr Δ'.ok hb hu (hv v) (hv w) hp hp (hq (.trans r (.trans (.symm r) s))) (hq s)
      (.rfl hp.regular.2 hp) (connected_of_baseEqR Δ'.ok (p := .trans r (.trans (.symm r) s))
        (.law (.tr (.sym (.assoc _ _ _)) (.tr (.trans_congr (.trans_symm r) (.rfl s))
          (.refl_trans s)))))
  · exact h.then ((tr s e).then (.assoc Δ'.ok hb hu (hv v) (hv v') (hv w) hp (hq r) (hq s)))

/-- A path is a member of its own class. -/
theorem mem_cls {u p : Tm S} {v : G.Vertex} (hp : Δ.Has p (.id .base u (.vertex v))) :
    cls (R := R) Δ u v p Δ (.id Δ.toWorld) v p := by
  obtain ⟨hb, hu, hv⟩ := hp.regular.2.id_inv
  refine .inl ⟨.refl v, ?_⟩
  simp only [Hom.id, Exp.subst_var]
  exact (Connected.trans_refl Δ.ok hb hu hv hp).flip

/-- A path in the same class differs by a base path, or the calculus is collapsed. -/
theorem of_cls_eq_or {u p p' : Tm S} {v v' : G.Vertex}
    (hp' : Δ.Has p' (.id .base u (.vertex v'))) (e : cls (R := R) Δ u v p = cls Δ u v' p') :
    (∃ r : BasePath G v v', Connected R Δ.ctx (.id .base u (.vertex v')) p'
      (Tm.trans .base u (.vertex v) (.vertex v') p (quote S r))) ∨ Collapsed S R := by
  have := mem_cls hp'
  rw [← e] at this
  simpa only [cls, Hom.id, Exp.subst_var] using this

/-! ## Unique lifts along paths -/

/-- Each witness of `u` at `(a, refl a)` is the restriction of exactly one witness of `u`. -/
def Lifts (S : Families.{u} G) (R : Relations G) (s : Form) : Prop :=
  ∀ {Δ : LiveWorld S R} {A T : Ty S} {a u : Tm S} (h : Δ.Has a A), (Δ.path h).Has u T → form T = s →
    ∀ y : Val s Δ, Good s (u.subst (Hom.base h).sub) y →
      ∃ x : Val s (Δ.path h), Good s u x ∧ res (Hom.base h) x = y ∧
        ∀ x', Good s u x' → res (Hom.base h) x' = y → x' = x

namespace Lifts

variable {A T : Ty S} {a b p v : Tm S}

theorem base_inj (H : Lifts S R s) (h : Δ.Has a A) (hu : (Δ.path h).Has v T) (e : form T = s)
    {x x' : Val s (Δ.path h)} (hx : Good s v x) (hx' : Good s v x')
    (E : res (Hom.base h) x = res (Hom.base h) x') : x = x' := by
  obtain ⟨z, _, _, hz⟩ := H h hu e _ (hx'.res (Hom.base h))
  rw [hz x hx E, hz x' hx' rfl]

/-- Two witnesses that agree at some `(b, p)` agree. -/
theorem at_inj (H : Lifts S R s) (h : Δ.Has a A) (hu : (Δ.path h).Has v T) (e : form T = s)
    (hp : Δ.Has p (.id A a b)) {x x' : Val s (Δ.path h)} (hx : Good s v x) (hx' : Good s v x')
    (E : res (Hom.at h hp) x = res (Hom.at h hp) x') : x = x' := by
  refine H.base_inj h hu e hx hx' (Hom.chain h (fun θ => res θ x = res θ x')
    (fun h' hp' m E => ?_) hp E)
  simp only [← res_res] at E ⊢
  rw [H.base_inj h' (hu.sub m) ((form_subst _ _).trans e) (hx.res m)
    (hx'.res m) E]

/-- Each witness at `(b, p)` is the restriction of a witness. -/
theorem at_surj (H : Lifts S R s) (h : Δ.Has a A) (hu : (Δ.path h).Has v T) (e : form T = s)
    (hp : Δ.Has p (.id A a b)) {y : Val s Δ} (hy : Good s (v.subst (Hom.at h hp).sub) y) :
    ∃ x : Val s (Δ.path h), Good s v x ∧ res (Hom.at h hp) x = y := by
  obtain ⟨z, hz, E⟩ := Hom.chain h (fun θ => ∃ z : Val s Δ, Good s (v.subst θ.sub) z ∧
      ∀ x : Val s (Δ.path h), Good s v x → res θ x = z → res (Hom.at h hp) x = y)
    (fun h' hp' m ⟨z, hz, E⟩ => by
      rw [Hom.subst_comp] at hz
      obtain ⟨x, hx, ex, _⟩ := H h' (hu.sub m) ((form_subst _ _).trans e) z hz
      refine ⟨res (Hom.at h' hp') x, by rw [Hom.subst_comp]; exact hx.res _, fun x' hx' ex' => ?_⟩
      rw [← res_res] at ex'
      refine E x' hx' ?_
      rw [← res_res, H.at_inj h' (hu.sub m) ((form_subst _ _).trans e) hp'
        (hx'.res m) hx ex', ex])
    hp ⟨y, hy, fun _ _ e => e⟩
  obtain ⟨x, hx, ex, _⟩ := H h hu e z hz
  exact ⟨x, hx, E x hx ex⟩

theorem leaf : Lifts S R .leaf := by
  intro Δ A T a u h hu hf y ⟨v, p, hp, ey⟩
  obtain rfl : T = .base := by cases T <;> simp only [form, reduceCtorEq] at hf ⊢
  have hB : Derivable R (.ty (Δ.path h).ctx (.id .base u (.vertex v))) :=
    .id (.base (Δ.path h).ok) hu (.vertex v (Δ.path h).ok)
  obtain ⟨hq, e⟩ := jOver_spec h hB hp
  subst ey
  refine ⟨_, ⟨v, _, hq, rfl⟩, ?_, ?_⟩
  · rw [res_cls]
    refine (cls_eq hp (.refl v) (e.then ?_)).symm
    obtain ⟨hb, hu, hv⟩ := hp.regular.2.id_inv
    exact (Connected.trans_refl Δ.ok hb hu hv hp).flip
  · rintro _ ⟨v', p', hp', rfl⟩ e'
    rw [res_cls] at e'
    obtain ⟨r, hr⟩ | hc := of_cls_eq_or hp e'
    · refine cls_eq hp' r (connected_of_base h hq ?_ ?_)
      · exact .trans (Δ.path h).ok (.base (Δ.path h).ok) hu (.vertex v' (Δ.path h).ok)
          (.vertex v (Δ.path h).ok) hp' (.quote (Δ.path h).ok r)
      · simp only [Tm.trans_subst, quote_subst, Exp.subst]
        exact e.then hr
    · exact hc.cls_eq ..

theorem pair (H : Lifts S R s) (H' : Lifts S R t) : Lifts S R (.pair s t) := by
  intro Δ A T a u h hu hf y ⟨h₁, h₂⟩
  obtain ⟨X, Y, rfl⟩ : ∃ X Y, T = .sig X Y := by
    cases T <;> simp only [form, reduceCtorEq] at hf ⊢
    exact ⟨_, _, rfl⟩
  simp only [form, Form.pair.injEq] at hf
  obtain ⟨hX, hY⟩ := hu.regular.2.sig_inv
  obtain ⟨x, hx, ex, ux⟩ := H h (.fst hX hY hu) hf.1 y.1 h₁
  obtain ⟨x', hx', ex', ux'⟩ := H' h (.snd hX hY hu) ((form_subst _ _).trans hf.2) y.2 h₂
  exact ⟨(x, x'), ⟨hx, hx'⟩, Prod.ext ex ex', fun z hz ez =>
    Prod.ext (ux _ hz.1 (congrArg Prod.fst ez)) (ux' _ hz.2 (congrArg Prod.snd ez))⟩

theorem nat : Lifts S R .nat := by
  intro Δ A T a u h hu hf y hy
  obtain rfl : T = .nat := by cases T <;> simp only [form, reduceCtorEq] at hf ⊢
  obtain ⟨k, hy, rfl⟩ := hy
  have hN := hu.regular.2.nat_inv
  refine ⟨(⟨numSet S R k⟩ : ULift (Nat → Prop)),
    ⟨k, ?_, rfl⟩, rfl, fun x' _ e => ?_⟩
  · refine connected_of_base h hu (.numeral hN (Δ.path h).ok k) ?_
    rw [numeral_subst]; exact hy
  · cases e; rfl

theorem none : Lifts S R .none := fun _ _ _ _ _ => ⟨⟨⟩, trivial, rfl, fun _ _ _ => rfl⟩

end Lifts

end ComputationalPaths.DependentPath
