/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Worlds

/-!
# Witnesses in all worlds

A *witness* of a point `u` of the base in a world `Δ` is a vertex `v` with a path from `u` to
`v` in `Δ`.  Two witnesses count as the same if a base path accounts for the difference.  A
witness of a pair is a pair of witnesses.  **A witness of a function `f` in `Δ` turns a
witness of `a`, in any world over `Δ`, into a witness of `f a`**, and it commutes with maps of
worlds.  Identity types and families carry no data.

* `Form`, `form`: the form of a type, with its base types, pairs and functions.
* `Val s Δ`: the raw data of a witness, and `res θ`: its restriction along a map of worlds.
  Restriction is strictly functorial, because substitution is.
* `Good s u x`: `x` is a witness of `u`.
* `Lifts s`: a witness at `(a, refl a)` comes from exactly one witness over `Δ.path a`.  This
  is path induction for witnesses.  `Lifts.at_inj` and `Lifts.at_surj` give the same at every
  `(b, p)`.

`WitnessLift.lean` proves `Lifts s` for every form.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World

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
  /-- A type without data: a family, an identity type or a type of the universe. -/
  | none

/-- The form of a type. -/
def form : {k : Kind} → Exp S k → Form
  | _, .base => .leaf
  | _, .sig A B => .pair (form A) (form B)
  | _, .pi A B => .fn (form A) (form B)
  | _, _ => .none

@[simp] theorem form_subst {k : Kind} (t : Exp S k) : ∀ σ : Nat → Tm S,
    form (t.subst σ) = form t := by
  induction t <;> intro σ <;> simp_all only [Exp.subst, form]

@[simp] theorem form_ren {k : Kind} (t : Exp S k) (ρ : Nat → Nat) : form (t.ren ρ) = form t := by
  rw [Exp.ren_eq_subst, form_subst]

/-- The data of a witness of the form `s` in the world `Δ`.  For the base type it is a set of
vertices with paths, in every world over `Δ`. -/
def Val : Form → World S R → Type u
  | .leaf, Δ => ∀ Δ', Hom Δ' Δ → G.Vertex → Tm S → Prop
  | .pair s t, Δ => Val s Δ × Val t Δ
  | .fn s t, Δ => ∀ Δ', Hom Δ' Δ → Tm S → Val s Δ' → Val t Δ'
  | .none, _ => PUnit

/-- The data at terms where a witness says nothing. -/
def Val.dflt : (s : Form) → (Δ : World S R) → Val s Δ
  | .leaf, _ => fun _ _ _ _ => False
  | .pair s t, Δ => (dflt s Δ, dflt t Δ)
  | .fn _ t, _ => fun Δ' _ _ _ => dflt t Δ'
  | .none, _ => ⟨⟩

/-- Restriction along a map of worlds. -/
def res : {s : Form} → {Δ Δ' : World S R} → Hom Δ' Δ → Val s Δ → Val s Δ'
  | .leaf, _, _, θ, c => fun Δ'' ρ => c Δ'' (θ.comp ρ)
  | .pair _ _, _, _, θ, x => (res θ x.1, res θ x.2)
  | .fn _ _, _, _, θ, φ => fun Δ'' ρ => φ Δ'' (θ.comp ρ)
  | .none, _, _, _, x => x

variable {s t : Form} {Δ Δ₁ Δ₂ : World S R}

theorem res_id : ∀ {s : Form} (x : Val s Δ), res (.id Δ) x = x
  | .leaf, _ => rfl
  | .pair _ _, x => Prod.ext (res_id x.1) (res_id x.2)
  | .fn _ _, _ => rfl
  | .none, _ => rfl

theorem res_res : ∀ {s : Form} (θ : Hom Δ₁ Δ) (ρ : Hom Δ₂ Δ₁) (x : Val s Δ),
    res ρ (res θ x) = res (θ.comp ρ) x
  | .leaf, θ, ρ, c => funext fun Δ' => funext fun τ => congrArg (c Δ') (Hom.assoc θ ρ τ).symm
  | .pair _ _, θ, ρ, x => Prod.ext (res_res θ ρ x.1) (res_res θ ρ x.2)
  | .fn _ _, θ, ρ, φ => funext fun Δ' => funext fun τ => congrArg (φ Δ') (Hom.assoc θ ρ τ).symm
  | .none, _, _, _ => rfl

/-! ## Witnesses -/

/-- All witnesses that come from the vertex `v` and the path `p` by base paths. -/
def cls (Δ : World S R) (u : Tm S) (v : G.Vertex) (p : Tm S) : Val .leaf Δ :=
  fun Δ' ρ v' p' => ∃ r : BasePath G v v',
    Connected R Δ'.ctx (.id .base (u.subst ρ.sub) (.vertex v')) p'
      (Tm.trans .base (u.subst ρ.sub) (.vertex v) (.vertex v') (p.subst ρ.sub) (quote S r))

theorem res_cls (θ : Hom Δ₁ Δ) (u : Tm S) (v : G.Vertex) (p : Tm S) :
    res θ (cls Δ u v p) = cls Δ₁ (u.subst θ.sub) v (p.subst θ.sub) := by
  funext Δ' ρ v' p'
  simp only [res, cls, Hom.subst_comp]

/-- `x` is a witness of `u` in the world `Δ`. -/
def Good : (s : Form) → {Δ : World S R} → Tm S → Val s Δ → Prop
  | .leaf, Δ, u, c => ∃ v p, Δ.Has p (.id .base u (.vertex v)) ∧ c = cls Δ u v p
  | .pair s t, _, u, x => Good s (.fst u) x.1 ∧ Good t (.snd u) x.2
  | .fn s t, Δ, f, φ =>
      (∀ Δ' (ρ : Hom Δ' Δ) a x, (∃ T, Δ'.Has (.app (f.subst ρ.sub) a) T) → Good s a x →
        Good t (.app (f.subst ρ.sub) a) (φ Δ' ρ a x) ∧ ∀ Δ'' (θ : Hom Δ'' Δ'),
          φ Δ'' (ρ.comp θ) (a.subst θ.sub) (res θ x) = res θ (φ Δ' ρ a x)) ∧
      ∀ Δ' (ρ : Hom Δ' Δ) a x, ¬ ((∃ T, Δ'.Has (.app (f.subst ρ.sub) a) T) ∧ Good s a x) →
        φ Δ' ρ a x = .dflt t Δ'
  | .none, _, _, _ => True

theorem Good.res : ∀ {s : Form} {Δ Δ₁ : World S R} {u : Tm S} {x : Val s Δ}, Good s u x →
    ∀ θ : Hom Δ₁ Δ, Good s (u.subst θ.sub) (DependentPath.res θ x)
  | .leaf, _, _, _, _, ⟨v, p, hp, e⟩, θ => ⟨v, _, hp.sub θ, e ▸ res_cls θ _ v p⟩
  | .pair _ _, _, _, _, _, h, θ => ⟨h.1.res θ, h.2.res θ⟩
  | .fn _ _, _, _, _, _, h, θ => by
      refine ⟨fun Δ' ρ a x ha hx => ?_, fun Δ' ρ a x hx => ?_⟩
      · rw [← Hom.subst_comp] at ha ⊢
        refine ⟨(h.1 Δ' (θ.comp ρ) a x ha hx).1, fun Δ'' τ => ?_⟩
        have := (h.1 Δ' (θ.comp ρ) a x ha hx).2 Δ'' τ
        rwa [Hom.assoc] at this
      · rw [← Hom.subst_comp] at hx
        exact h.2 Δ' (θ.comp ρ) a x hx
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
  refine propext ⟨fun ⟨s, h⟩ => ⟨.trans (.symm r) s, ?_⟩, fun ⟨s, h⟩ => ⟨.trans r s, ?_⟩⟩
  · refine h.then (Connected.flip (Connected.then (tr (.trans (.symm r) s) e) ?_))
    refine (Connected.assoc Δ'.ok hb hu (hv v) (hv v') (hv w) hp (hq r)
      (hq (.trans (.symm r) s))).then ?_
    refine .trans_congr Δ'.ok hb hu (hv v) (hv w) hp hp (hq (.trans r (.trans (.symm r) s))) (hq s)
      (.rfl hp.regular.2 hp) (connected_of_baseEqR Δ'.ok (p := .trans r (.trans (.symm r) s))
        (.law (.tr (.sym (.assoc _ _ _)) (.tr (.trans_congr (.trans_symm r) (.rfl s))
          (.refl_trans s)))))
  · exact h.then ((tr s e).then (.assoc Δ'.ok hb hu (hv v) (hv v') (hv w) hp (hq r) (hq s)))

end ComputationalPaths.DependentPath
