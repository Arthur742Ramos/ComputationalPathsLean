/-
  ComputationalPaths.Path.Rewriting.NominalRewriteDeep
  Nominal terms: names, permutations, freshness and alpha-equivalence

  Terms are built from atoms (names), variables, application and abstraction of
  a name. A permutation is a list of swaps of two names and acts on all names in
  a term, bound ones too.

  - permutations: composition, inverse, the action on terms, depth and size
  - freshness, and its invariance under permutations
  - `AlphaEq`: alpha-equivalence, defined with swaps; it is an equivalence
    relation, preserved by permutations, and preserves freshness
  - `substAtom` replaces names without renaming binders, so it captures and does
    not respect `AlphaEq`
  - one-hole contexts, plugging, composition and the action of permutations

  A variable `var n` is a constant: permutations fix it, and there are no
  suspended permutations. Unification, matching and rewriting modulo alpha are
  not treated.
-/

import ComputationalPaths.Path.Basic

/-!
# Nominal terms and alpha-equivalence

Terms `NomTerm` over atoms, permutations as lists of swaps, freshness and contexts.

- `AlphaEq` is an equivalence relation (`AlphaEq.equivalence`), stable under permutations
  (`AlphaEq.perm`) and preserving fresh names (`AlphaEq.fresh_iff`).
- `substAtom_capture`: naive replacement of names does not respect `AlphaEq`.
- Contexts: `plug_compose` and `perm_plug`.

Variables are constants, and no unification or rewriting relation is defined.
-/

namespace ComputationalPaths.NominalRewriteDeep

open ComputationalPaths

-- ==========================================
-- Section 1: Names and permutations
-- ==========================================

abbrev Atom := Nat

structure Swap where
  a : Atom
  b : Atom
deriving DecidableEq, Repr

abbrev Perm := List Swap

def applySwap (s : Swap) (x : Atom) : Atom :=
  if x = s.a then s.b
  else if x = s.b then s.a
  else x

def applyPerm (pi : Perm) (x : Atom) : Atom :=
  pi.foldl (fun acc s => applySwap s acc) x

def idPerm : Perm := []

def composePerm (pi1 pi2 : Perm) : Perm := pi1 ++ pi2

def inversePerm (pi : Perm) : Perm := pi.reverse

theorem applySwap_invol (s : Swap) (x : Atom) :
    applySwap s (applySwap s x) = x := by
  unfold applySwap
  split <;> split <;> simp_all <;> omega

theorem applyPerm_compose (pi1 pi2 : Perm) (x : Atom) :
    applyPerm (composePerm pi1 pi2) x = applyPerm pi2 (applyPerm pi1 x) := by
  simp [composePerm, applyPerm, List.foldl_append]

theorem applyPerm_inverse (pi : Perm) (x : Atom) :
    applyPerm (inversePerm pi) (applyPerm pi x) = x := by
  induction pi generalizing x with
  | nil => rfl
  | cons s pi ih =>
    have h : applyPerm (inversePerm (s :: pi)) (applyPerm (s :: pi) x) =
        applySwap s (applyPerm (inversePerm pi) (applyPerm pi (applySwap s x))) := by
      simp [inversePerm, applyPerm, List.foldl_append]
    rw [h, ih, applySwap_invol]

theorem applyPerm_injective (pi : Perm) {x y : Atom}
    (h : applyPerm pi x = applyPerm pi y) : x = y := by
  have := _root_.congrArg (applyPerm (inversePerm pi)) h
  rwa [applyPerm_inverse, applyPerm_inverse] at this

/-- A permutation conjugates a swap to the swap of the images. -/
theorem applyPerm_swap_conj (pi : Perm) (a b x : Atom) :
    applyPerm pi (applySwap ⟨a, b⟩ x) =
      applySwap ⟨applyPerm pi a, applyPerm pi b⟩ (applyPerm pi x) := by
  have inj : ∀ y, applyPerm pi x = applyPerm pi y ↔ x = y :=
    fun y => ⟨applyPerm_injective pi, fun h => by rw [h]⟩
  unfold applySwap
  simp only [inj]
  split
  · rfl
  · split <;> rfl

theorem applySwap_comm (a b x : Atom) : applySwap ⟨a, b⟩ x = applySwap ⟨b, a⟩ x := by
  unfold applySwap
  split <;> split <;> simp_all

-- ==========================================
-- Section 2: Nominal terms
-- ==========================================

inductive NomTerm where
  | atom : Atom → NomTerm
  | var  : Nat → NomTerm
  | app  : NomTerm → NomTerm → NomTerm
  | abs  : Atom → NomTerm → NomTerm
  | unit : NomTerm
deriving DecidableEq, Repr

def permTerm (pi : Perm) : NomTerm → NomTerm
  | NomTerm.atom a   => NomTerm.atom (applyPerm pi a)
  | NomTerm.var n    => NomTerm.var n
  | NomTerm.app t u  => NomTerm.app (permTerm pi t) (permTerm pi u)
  | NomTerm.abs a t  => NomTerm.abs (applyPerm pi a) (permTerm pi t)
  | NomTerm.unit     => NomTerm.unit

theorem permTerm_id (t : NomTerm) : permTerm idPerm t = t := by
  induction t with
  | atom a => simp [permTerm, idPerm, applyPerm]
  | var n => rfl
  | app t u iht ihu => simp [permTerm, iht, ihu]
  | abs a t ih => simp [permTerm, idPerm, applyPerm]; exact ih
  | unit => rfl

theorem permTerm_compose (pi1 pi2 : Perm) (t : NomTerm) :
    permTerm (composePerm pi1 pi2) t = permTerm pi2 (permTerm pi1 t) := by
  induction t with
  | atom a => simp [permTerm, applyPerm_compose]
  | var _ => rfl
  | app t u iht ihu => simp [permTerm, iht, ihu]
  | abs a t ih => simp [permTerm, applyPerm_compose, ih]
  | unit => rfl

/-- The composition law on terms as a path. -/
def permTermComposePath (pi1 pi2 : Perm) (t : NomTerm) :
    Path (permTerm (composePerm pi1 pi2) t) (permTerm pi2 (permTerm pi1 t)) :=
  Path.mk [] (permTerm_compose pi1 pi2 t)

/-- Permutations with the same action on names act in the same way on terms. -/
theorem permTerm_congr {pi rho : Perm} (h : ∀ x, applyPerm pi x = applyPerm rho x)
    (t : NomTerm) : permTerm pi t = permTerm rho t := by
  induction t with
  | atom a => simp [permTerm, h]
  | var _ => rfl
  | app t u iht ihu => simp [permTerm, iht, ihu]
  | abs a t ih => simp [permTerm, h, ih]
  | unit => rfl

/-- Swapping the same two names twice does nothing, in either order. -/
theorem permTerm_swap_swap (a b : Atom) (t : NomTerm) :
    permTerm [⟨a, b⟩] (permTerm [⟨b, a⟩] t) = t := by
  rw [← permTerm_compose]
  refine (permTerm_congr (rho := idPerm) (fun x => ?_) t).trans (permTerm_id t)
  show applySwap ⟨a, b⟩ (applySwap ⟨b, a⟩ x) = x
  rw [applySwap_comm b a, applySwap_invol]

-- ==========================================
-- Section 3: Depth and size
-- ==========================================

def depth : NomTerm → Nat
  | NomTerm.atom _   => 0
  | NomTerm.var _    => 0
  | NomTerm.app t u  => 1 + max (depth t) (depth u)
  | NomTerm.abs _ t  => 1 + depth t
  | NomTerm.unit     => 0

def termSize : NomTerm → Nat
  | NomTerm.atom _   => 1
  | NomTerm.var _    => 1
  | NomTerm.app t u  => 1 + termSize t + termSize u
  | NomTerm.abs _ t  => 1 + termSize t
  | NomTerm.unit     => 1

theorem depth_perm (pi : Perm) (t : NomTerm) :
    depth (permTerm pi t) = depth t := by
  induction t with
  | atom _ => rfl
  | var _ => rfl
  | app t u iht ihu => simp [permTerm, depth, iht, ihu]
  | abs _ t ih => simp [permTerm, depth, ih]
  | unit => rfl

theorem size_perm (pi : Perm) (t : NomTerm) :
    termSize (permTerm pi t) = termSize t := by
  induction t with
  | atom _ => rfl
  | var _ => rfl
  | app t u iht ihu => simp [permTerm, termSize, iht, ihu]
  | abs _ t ih => simp [permTerm, termSize, ih]
  | unit => rfl

-- ==========================================
-- Section 4: Free atoms and freshness
-- ==========================================

def freeAtoms : NomTerm → List Atom
  | NomTerm.atom a   => [a]
  | NomTerm.var _    => []
  | NomTerm.app t u  => freeAtoms t ++ freeAtoms u
  | NomTerm.abs a t  => (freeAtoms t).filter (· != a)
  | NomTerm.unit     => []

def isFresh (a : Atom) (t : NomTerm) : Prop :=
  a ∉ freeAtoms t

instance {a : Atom} {t : NomTerm} : Decidable (isFresh a t) :=
  inferInstanceAs (Decidable (a ∉ freeAtoms t))

theorem fresh_unit (a : Atom) : isFresh a NomTerm.unit := by
  simp [isFresh, freeAtoms]

theorem fresh_var (a : Atom) (n : Nat) : isFresh a (NomTerm.var n) := by
  simp [isFresh, freeAtoms]

theorem fresh_app (a : Atom) (t u : NomTerm)
    (ht : isFresh a t) (hu : isFresh a u) :
    isFresh a (NomTerm.app t u) := by
  simp [isFresh, freeAtoms] at *
  exact ⟨ht, hu⟩

theorem fresh_abs_same (a : Atom) (t : NomTerm) :
    isFresh a (NomTerm.abs a t) := by
  unfold isFresh freeAtoms
  simp [List.mem_filter]

theorem fresh_abs_diff (a b : Atom) (t : NomTerm)
    (_hab : a ≠ b) (ht : isFresh a t) :
    isFresh a (NomTerm.abs b t) := by
  unfold isFresh freeAtoms
  simp [List.mem_filter]
  intro h; exact absurd h ht

theorem fresh_abs_iff (c a : Atom) (t : NomTerm) :
    isFresh c (NomTerm.abs a t) ↔ c = a ∨ isFresh c t := by
  by_cases h : c = a <;> simp [isFresh, freeAtoms, h]

theorem freeAtoms_perm (pi : Perm) (t : NomTerm) :
    freeAtoms (permTerm pi t) = (freeAtoms t).map (applyPerm pi) := by
  induction t with
  | atom a => rfl
  | var _ => rfl
  | app t u iht ihu => simp [permTerm, freeAtoms, iht, ihu]
  | abs a t ih =>
    have h : ((fun x => x != applyPerm pi a) ∘ applyPerm pi) = (fun x => x != a) := by
      funext x
      by_cases hx : x = a
      · simp [hx]
      · have : applyPerm pi x ≠ applyPerm pi a := fun h => hx (applyPerm_injective pi h)
        show (applyPerm pi x != applyPerm pi a) = (x != a)
        rw [bne_iff_ne.mpr this, bne_iff_ne.mpr hx]
    simp [permTerm, freeAtoms, ih, List.filter_map, h]
  | unit => rfl

/-- Freshness is preserved and reflected by permutations. -/
theorem isFresh_perm (pi : Perm) (a : Atom) (t : NomTerm) :
    isFresh (applyPerm pi a) (permTerm pi t) ↔ isFresh a t := by
  unfold isFresh
  rw [freeAtoms_perm]
  refine not_congr ⟨fun h => ?_, List.mem_map_of_mem⟩
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h
  exact applyPerm_injective pi he ▸ hx

-- ==========================================
-- Section 5: Alpha-equivalence
-- ==========================================

/-- Alpha-equivalence. Abstractions of different names `a` and `b` are related
if `a` is fresh for the body under `b` and the bodies agree after swapping the
two names in one of them. -/
inductive AlphaEq : NomTerm → NomTerm → Prop
  | atom (a : Atom) : AlphaEq (.atom a) (.atom a)
  | var (n : Nat) : AlphaEq (.var n) (.var n)
  | unit : AlphaEq .unit .unit
  | app {t t' u u' : NomTerm} : AlphaEq t t' → AlphaEq u u' →
      AlphaEq (.app t u) (.app t' u')
  | abs (a : Atom) {t u : NomTerm} : AlphaEq t u → AlphaEq (.abs a t) (.abs a u)
  | absDiff {a b : Atom} {t u : NomTerm} : a ≠ b → isFresh a u →
      AlphaEq t (permTerm [⟨a, b⟩] u) → AlphaEq (.abs a t) (.abs b u)

namespace AlphaEq

theorem refl : ∀ t : NomTerm, AlphaEq t t
  | .atom a => .atom a
  | .var n => .var n
  | .unit => .unit
  | .app t u => .app (refl t) (refl u)
  | .abs a t => .abs a (refl t)

/-- Permutations preserve alpha-equivalence. -/
theorem perm (pi : Perm) {t u : NomTerm} (h : AlphaEq t u) :
    AlphaEq (permTerm pi t) (permTerm pi u) := by
  induction h with
  | atom a => exact .atom _
  | var n => exact .var n
  | unit => exact .unit
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | abs a _ ih => exact .abs _ ih
  | @absDiff a b t u hab hf _ ih =>
    refine .absDiff (fun h => hab (applyPerm_injective pi h))
      ((isFresh_perm pi a u).mpr hf) ?_
    have e : permTerm pi (permTerm [⟨a, b⟩] u) =
        permTerm [⟨applyPerm pi a, applyPerm pi b⟩] (permTerm pi u) := by
      rw [← permTerm_compose, ← permTerm_compose]
      refine permTerm_congr (fun x => ?_) u
      rw [applyPerm_compose, applyPerm_compose]
      exact applyPerm_swap_conj pi a b x
    rwa [e] at ih

/-- Alpha-equivalent terms have the same fresh names. -/
theorem fresh_iff {t u : NomTerm} (h : AlphaEq t u) (c : Atom) :
    isFresh c t ↔ isFresh c u := by
  induction h generalizing c with
  | atom a => rfl
  | var n => rfl
  | unit => rfl
  | app _ _ ih1 ih2 =>
    have h1 := ih1 c
    have h2 := ih2 c
    simp only [isFresh, freeAtoms, List.mem_append, not_or] at h1 h2 ⊢
    rw [h1, h2]
  | abs a _ ih => rw [fresh_abs_iff, fresh_abs_iff, ih c]
  | @absDiff a b t u hab hf _ ih =>
    have hsw : ∀ d, isFresh (applySwap ⟨a, b⟩ d) (permTerm [⟨a, b⟩] u) ↔ isFresh d u :=
      fun d => isFresh_perm [⟨a, b⟩] d u
    rw [fresh_abs_iff, fresh_abs_iff, ih c]
    by_cases hca : c = a
    · subst hca
      exact ⟨fun _ => Or.inr hf, fun _ => Or.inl rfl⟩
    by_cases hcb : c = b
    · subst hcb
      have e : applySwap ⟨a, c⟩ a = c := by simp [applySwap]
      have := hsw a
      rw [e] at this
      exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr (this.mpr hf)⟩
    have e : applySwap ⟨a, b⟩ c = c := by simp [applySwap, hca, hcb]
    have := hsw c
    rw [e] at this
    simp only [hca, hcb, false_or, this]

theorem symm {t u : NomTerm} (h : AlphaEq t u) : AlphaEq u t := by
  induction h with
  | atom a => exact .atom a
  | var n => exact .var n
  | unit => exact .unit
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | abs a _ ih => exact .abs a ih
  | @absDiff a b t u hab hf h ih =>
    refine .absDiff (Ne.symm hab) ?_ ?_
    · -- `b` is fresh for `t` because `a` is fresh for `u`
      rw [h.fresh_iff b]
      have e : applySwap ⟨a, b⟩ a = b := by simp [applySwap]
      have := (isFresh_perm [⟨a, b⟩] a u).mpr hf
      rwa [show applyPerm [⟨a, b⟩] a = b from e] at this
    · have h' := ih.perm [⟨b, a⟩]
      rwa [permTerm_swap_swap] at h'

/-- Permutations that agree on the free names of a term give alpha-equivalent
results. -/
theorem perm_of_agree (t : NomTerm) : ∀ pi rho : Perm,
    (∀ x ∈ freeAtoms t, applyPerm pi x = applyPerm rho x) →
    AlphaEq (permTerm pi t) (permTerm rho t) := by
  induction t with
  | atom a =>
    intro pi rho h
    simp only [permTerm, h a (by simp [freeAtoms])]
    exact .atom _
  | var n => intro _ _ _; exact .var n
  | unit => intro _ _ _; exact .unit
  | app t u iht ihu =>
    intro pi rho h
    exact .app (iht pi rho fun x hx => h x (List.mem_append_left _ hx))
      (ihu pi rho fun x hx => h x (List.mem_append_right _ hx))
  | abs d s ih =>
    intro pi rho h
    have h' : ∀ x ∈ freeAtoms s, x ≠ d → applyPerm pi x = applyPerm rho x :=
      fun x hx hne => h x (by simp [freeAtoms, hx, hne])
    by_cases hd : applyPerm pi d = applyPerm rho d
    · simp only [permTerm, hd]
      refine .abs _ (ih pi rho fun x hx => ?_)
      by_cases hxd : x = d
      · rw [hxd, hd]
      · exact h' x hx hxd
    · refine .absDiff hd ?_ ?_
      · intro hm
        rw [freeAtoms_perm] at hm
        obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
        by_cases hxd : x = d
        · exact hd (by rw [← he, hxd])
        · exact hxd (applyPerm_injective pi ((h' x hx hxd).trans he))
      · rw [← permTerm_compose]
        refine ih _ _ fun x hx => ?_
        rw [applyPerm_compose]
        show _ = applySwap ⟨applyPerm pi d, applyPerm rho d⟩ (applyPerm rho x)
        by_cases hxd : x = d
        · rw [hxd]
          unfold applySwap
          rw [if_neg (Ne.symm hd), if_pos rfl]
        · have h1 : applyPerm rho x ≠ applyPerm pi d := fun e =>
            hxd (applyPerm_injective pi ((h' x hx hxd).trans e))
          have h2 : applyPerm rho x ≠ applyPerm rho d := fun e =>
            hxd (applyPerm_injective rho e)
          simp [applySwap, h1, h2, h' x hx hxd]

private theorem trans_aux (n : Nat) : ∀ t : NomTerm, termSize t = n →
    ∀ u v, AlphaEq t u → AlphaEq u v → AlphaEq t v := by
  induction n using Nat.strongRecOn with
  | ind n IH =>
    intro t hn u v htu huv
    have ih : ∀ s : NomTerm, termSize s < n → ∀ u v, AlphaEq s u → AlphaEq u v →
        AlphaEq s v := fun s hs => IH _ hs s rfl
    cases htu with
    | atom a => exact huv
    | var k => exact huv
    | unit => exact huv
    | @app t1 t1' t2 t2' h1 h2 =>
      cases huv with
      | app k1 k2 =>
        exact .app (ih t1 (by simp [termSize] at hn; omega) _ _ h1 k1)
          (ih t2 (by simp [termSize] at hn; omega) _ _ h2 k2)
    | @abs a t1 u1 h1 =>
      have hs : termSize t1 < n := by simp [termSize] at hn; omega
      cases huv with
      | abs _ k => exact .abs a (ih t1 hs _ _ h1 k)
      | absDiff hac hf k => exact .absDiff hac hf (ih t1 hs _ _ h1 k)
    | @absDiff a b t1 u1 hab hf h1 =>
      have hs : termSize t1 < n := by simp [termSize] at hn; omega
      cases huv with
      | @abs _ _ w k =>
        exact .absDiff hab ((k.fresh_iff a).mp hf) (ih t1 hs _ _ h1 (k.perm _))
      | @absDiff _ c _ w hbc hbw k =>
        have h2 : AlphaEq t1 (permTerm [⟨a, b⟩] (permTerm [⟨b, c⟩] w)) :=
          ih t1 hs _ _ h1 (k.perm _)
        by_cases hca : c = a
        · subst hca
          rw [permTerm_swap_swap] at h2
          exact .abs c h2
        have haw : isFresh a w := by
          have h3 : isFresh a (permTerm [⟨b, c⟩] w) := (k.fresh_iff a).mp hf
          have e : applySwap ⟨b, c⟩ a = a := by simp [applySwap, hab, Ne.symm hca]
          have := isFresh_perm [⟨b, c⟩] a w
          rw [show applyPerm [⟨b, c⟩] a = a from e] at this
          exact this.mp h3
        refine .absDiff (Ne.symm hca) haw (ih t1 hs _ _ h2 ?_)
        rw [← permTerm_compose]
        refine perm_of_agree w _ _ fun x hx => ?_
        have hxa : x ≠ a := fun e => haw (e ▸ hx)
        have hxb : x ≠ b := fun e => hbw (e ▸ hx)
        show applySwap ⟨a, b⟩ (applySwap ⟨b, c⟩ x) = applySwap ⟨a, c⟩ x
        by_cases hxc : x = c
        · simp [applySwap, hxc, Ne.symm hbc, hca]
        · simp [applySwap, hxa, hxb, hxc]

theorem trans {t u v : NomTerm} (h : AlphaEq t u) (k : AlphaEq u v) : AlphaEq t v :=
  trans_aux _ t rfl u v h k

theorem equivalence : Equivalence AlphaEq :=
  ⟨refl, symm, trans⟩

end AlphaEq

/-- Renaming the bound name of the identity. -/
theorem alphaEq_rename {a b : Atom} (h : a ≠ b) :
    AlphaEq (.abs a (.atom a)) (.abs b (.atom b)) := by
  refine .absDiff h (by simp [isFresh, freeAtoms, h]) ?_
  have e : permTerm [⟨a, b⟩] (.atom b) = .atom a := by
    simp [permTerm, applyPerm, applySwap, Ne.symm h]
  rw [e]
  exact .atom a

/-- A free name can't be exchanged with the bound one. -/
theorem not_alphaEq_swap_free {a b : Atom} (h : a ≠ b) :
    ¬ AlphaEq (.abs a (.atom b)) (.abs b (.atom a)) := by
  intro k
  cases k with
  | abs _ _ => exact h rfl
  | absDiff _ hf _ => exact hf (by simp [freeAtoms])

-- ==========================================
-- Section 6: Replacing names
-- ==========================================

/-- Replaces the free atom `a` by `b`. Binders are not renamed, so `b` can be
captured. -/
def substAtom (t : NomTerm) (a b : Atom) : NomTerm :=
  match t with
  | NomTerm.atom c   => if c = a then NomTerm.atom b else NomTerm.atom c
  | NomTerm.var n    => NomTerm.var n
  | NomTerm.app t u  => NomTerm.app (substAtom t a b) (substAtom u a b)
  | NomTerm.abs c t  => if c = a then NomTerm.abs c t
                         else NomTerm.abs c (substAtom t a b)
  | NomTerm.unit     => NomTerm.unit

theorem substAtom_self (t : NomTerm) (a : Atom) :
    substAtom t a a = t := by
  induction t with
  | atom c =>
    simp [substAtom]
    intro h; subst h; rfl
  | var _ => rfl
  | app t u iht ihu => simp [substAtom, iht, ihu]
  | abs c t ih =>
    simp [substAtom]
    intro _; exact ih
  | unit => rfl

/-- Capture: `substAtom` sends alpha-equivalent terms to terms that are not.
Replacing `a` by `b` under the binder `b` gives `abs b (atom b)`. -/
theorem substAtom_capture {a b c : Atom} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AlphaEq (.abs b (.atom a)) (.abs c (.atom a)) ∧
    substAtom (.abs b (.atom a)) a b = .abs b (.atom b) ∧
    ¬ AlphaEq (substAtom (.abs b (.atom a)) a b) (substAtom (.abs c (.atom a)) a b) := by
  have e1 : substAtom (.abs b (.atom a)) a b = .abs b (.atom b) := by
    simp [substAtom, Ne.symm hab]
  have e2 : substAtom (.abs c (.atom a)) a b = .abs c (.atom b) := by
    simp [substAtom, Ne.symm hac]
  refine ⟨.absDiff hbc (by simp [isFresh, freeAtoms, Ne.symm hab]) ?_, e1, ?_⟩
  · have e : permTerm [⟨b, c⟩] (.atom a) = .atom a := by
      simp [permTerm, applyPerm, applySwap, hab, hac]
    rw [e]
    exact .atom a
  · rw [e1, e2]
    intro k
    cases k with
    | abs _ _ => exact hbc rfl
    | absDiff _ hf _ => exact hf (by simp [freeAtoms])

-- ==========================================
-- Section 7: Contexts
-- ==========================================

inductive NomCtx where
  | hole  : NomCtx
  | appL  : NomCtx → NomTerm → NomCtx
  | appR  : NomTerm → NomCtx → NomCtx
  | absC  : Atom → NomCtx → NomCtx
deriving DecidableEq

def plug : NomCtx → NomTerm → NomTerm
  | NomCtx.hole,      t => t
  | NomCtx.appL c u,  t => NomTerm.app (plug c t) u
  | NomCtx.appR u c,  t => NomTerm.app u (plug c t)
  | NomCtx.absC a c,  t => NomTerm.abs a (plug c t)

def composeCtx : NomCtx → NomCtx → NomCtx
  | NomCtx.hole,     c2 => c2
  | NomCtx.appL c u, c2 => NomCtx.appL (composeCtx c c2) u
  | NomCtx.appR u c, c2 => NomCtx.appR u (composeCtx c c2)
  | NomCtx.absC a c, c2 => NomCtx.absC a (composeCtx c c2)

theorem plug_compose (c1 c2 : NomCtx) (t : NomTerm) :
    plug (composeCtx c1 c2) t = plug c1 (plug c2 t) := by
  induction c1 with
  | hole => rfl
  | appL c u ih => simp [composeCtx, plug, ih]
  | appR u c ih => simp [composeCtx, plug, ih]
  | absC a c ih => simp [composeCtx, plug, ih]

/-- Plugging into a composite context as a path. -/
def plugComposePath (c1 c2 : NomCtx) (t : NomTerm) :
    Path (plug (composeCtx c1 c2) t) (plug c1 (plug c2 t)) :=
  Path.mk [] (plug_compose c1 c2 t)

def permCtx (pi : Perm) : NomCtx → NomCtx
  | NomCtx.hole     => NomCtx.hole
  | NomCtx.appL c u => NomCtx.appL (permCtx pi c) (permTerm pi u)
  | NomCtx.appR u c => NomCtx.appR (permTerm pi u) (permCtx pi c)
  | NomCtx.absC a c => NomCtx.absC (applyPerm pi a) (permCtx pi c)

theorem perm_plug (pi : Perm) (c : NomCtx) (t : NomTerm) :
    plug (permCtx pi c) (permTerm pi t) = permTerm pi (plug c t) := by
  induction c with
  | hole => rfl
  | appL c u ih => simp [permCtx, plug, permTerm, ih]
  | appR u c ih => simp [permCtx, plug, permTerm, ih]
  | absC a c ih => simp [permCtx, plug, permTerm, ih]

/-- Equivariance of plugging as a path. -/
def permPlugPath (pi : Perm) (c : NomCtx) (t : NomTerm) :
    Path (plug (permCtx pi c) (permTerm pi t)) (permTerm pi (plug c t)) :=
  Path.mk [] (perm_plug pi c t)

end ComputationalPaths.NominalRewriteDeep
