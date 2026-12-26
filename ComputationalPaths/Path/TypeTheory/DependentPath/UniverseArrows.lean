/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseMeaning

/-!
# Arrows from functions on values

An arrow between two points of the universe at several corners is a family of bijections between
sets.  Here such an arrow comes from a function `Φ` on values: it sends the values of an element of
the first point to the values of an element of the second point, it commutes with restriction, and
it is a bijection for each element (`IsElMap`).  The elements are related by a map `m` of worlds.

* `Corners.At`: the values of the elements that are given by a map to the world with one more
  element.
* `IsElMap.arrow`: the arrow of `Φ` at each corner; `IsElMap.arrow_eq` says what it does to the
  components of a value, and `IsElMap.arrow_comp` that the arrows at two corners fit together.
* `IsElMap.sends_iff`, `IsElMap.exists_cyl`, `IsElMap.cyl_unique`: **two such functions with the
  same map `m` are joined by exactly one link in the universe**, if restriction along `m` is an
  equivalence.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u v

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}
  {Δ Δ' : World S X.rel} {K : Type}

/-- The points of the universe in the world `Δ`, at the corners `K`. -/
abbrev Points (Δ : World S X.rel) (K : Type) : Type _ :=
  Corners (meanings.{u, max u 1} S X.rel) Δ K

namespace Corners

/-- The value with the components `p`. -/
def eltVal (C : Points Δ K) (f : c.corners → K) (g : World.Hom c.world (Δ.elems C.pt.2))
    (p : ∀ k, (C.sys (f k)).el g) : Value c :=
  .elt fun Δ' θ k => (C.sys (f k)).trace (p k) Δ' θ

/-- `v` is a value of the element that is given by `g`. -/
def At (C : Points Δ K) (f : c.corners → K) (g : World.Hom c.world (Δ.elems C.pt.2))
    (v : Value c) : Prop :=
  ∃ p : ∀ k, (C.sys (f k)).el g, (∀ k l, (C.arrow (f k) (f l)).fn (p k) = p l) ∧
    v = C.eltVal f g p

variable {C : Points Δ K} {f : c.corners → K} {g : World.Hom c.world (Δ.elems C.pt.2)}
  {p q : ∀ k, (C.sys (f k)).el g}

theorem eltVal_inj (h : C.eltVal f g p = C.eltVal f g q) : p = q := by
  have h := Value.elt.inj h
  funext k
  exact (C.sys (f k)).trace_inj (funext fun Δ' => funext fun θ =>
    congrFun (congrFun (congrFun h Δ') θ) k)

theorem eltVal_res (τ : Map c' c) {g' : World.Hom c'.world (Δ.elems C.pt.2)}
    (h : g.comp τ.map = g') : (C.eltVal f g p).res τ =
      C.eltVal (f ∘ τ.fn) g' fun k => (C.sys (f (τ.fn k))).res τ.map h (p (τ.fn k)) := by
  refine congrArg Value.elt (funext fun Δ' => funext fun θ => funext fun k => ?_)
  exact (congrFun (congrFun ((C.sys (f (τ.fn k))).trace_res (p (τ.fn k)) τ.map h) Δ') θ).symm

theorem At.res {v : Value c} (H : C.At f g v) (τ : Map c' c)
    {g' : World.Hom c'.world (Δ.elems C.pt.2)} (h : g.comp τ.map = g') :
    C.At (f ∘ τ.fn) g' (v.res τ) := by
  obtain ⟨p, hp, rfl⟩ := H
  refine ⟨_, fun k l => ?_, eltVal_res τ h⟩
  dsimp only [Function.comp]
  rw [(C.arrow _ _).res, hp]

/-- The value of an element at one corner. -/
theorem at_one (C : Points Δ K) (k : K) {g : World.Hom Δ' (Δ.elems C.pt.2)} (x : (C.sys k).el g) :
    C.At (c := Δ'.stage Unit) (fun _ => k) g (C.eltVal (c := Δ'.stage Unit) (fun _ => k) g fun _ =>
      x) := ⟨fun _ => x, fun _ _ => C.arrow_self k x, rfl⟩

/-- The right values of an element. -/
theorem rt_el {C : SetsAt c} {ρ : Map c' c} {t : Tm S} {v : Value c'} :
    (Code.el C).Rt c' ρ t v ↔ ∃ g : World.Hom c'.world (c.world.elems C.pt.2),
      g.sub = cons t ρ.sub ∧ C.At ρ.fn g v := by
  constructor
  · rintro ⟨_, rfl, g, eg, p, hp, rfl⟩
    exact ⟨g, eg, p, hp, rfl⟩
  · rintro ⟨g, eg, p, hp, rfl⟩
    exact ⟨_, rfl, g, eg, p, hp, rfl⟩

theorem At.of_rt {C : SetsAt c} {ρ : Map c' c} {t : Tm S} {v : Value c'}
    (h : (Code.el C).Rt c' ρ t v) {g : World.Hom c'.world (c.world.elems C.pt.2)}
    (eg : g.sub = cons t ρ.sub) : C.At ρ.fn g v := by
  obtain ⟨g', eg', H⟩ := rt_el.1 h
  obtain rfl : g = g' := World.Hom.ext (eg.trans eg'.symm)
  exact H

end Corners

open Corners

/-- The function `Φ` sends the values of the element `g` of `C` to the values of the element `m ∘ g`
of `C'`.  It commutes with restriction, and it is a bijection for each `g`. -/
structure IsElMap (C C' : Points Δ K) (m : World.Hom (Δ.elems C.pt.2) (Δ.elems C'.pt.2))
    (Φ : ∀ c : Stage S, (c.corners → K) → World.Hom c.world (Δ.elems C.pt.2) → Value c → Value c) :
    Prop where
  /-- The new value is right. -/
  right : ∀ {c : Stage S} {f : c.corners → K} {g} {v : Value c}, C.At f g v →
    C'.At f (m.comp g) (Φ c f g v)
  /-- The function commutes with restriction. -/
  res : ∀ {c c' : Stage S} {f : c.corners → K} {g} {v : Value c}, C.At f g v →
    ∀ (τ : Map c' c) {g'}, g.comp τ.map = g' → Φ c' (f ∘ τ.fn) g' (v.res τ) = (Φ c f g v).res τ
  /-- It is injective. -/
  inj : ∀ {c : Stage S} {f : c.corners → K} {g} {v w : Value c}, C.At f g v → C.At f g w →
    Φ c f g v = Φ c f g w → v = w
  /-- It is surjective. -/
  surj : ∀ {c : Stage S} {f : c.corners → K} {g} {w : Value c}, C'.At f (m.comp g) w →
    ∃ v, C.At f g v ∧ Φ c f g v = w

namespace IsElMap

variable {C C' : Points Δ K} {m : World.Hom (Δ.elems C.pt.2) (Δ.elems C'.pt.2)}
  {Φ : ∀ c : Stage S, (c.corners → K) → World.Hom c.world (Δ.elems C.pt.2) → Value c → Value c}
  (H : IsElMap C C' m Φ)
include H

theorem exists_one (k : K) {g : World.Hom Δ' (Δ.elems C.pt.2)} (x : (C.sys k).el g) :
    ∃ x' : (C'.sys k).el (m.comp g), Φ (Δ'.stage Unit) (fun _ => k) g
      (C.eltVal (c := Δ'.stage Unit) (fun _ => k) g fun _ => x) =
        C'.eltVal (c := Δ'.stage Unit) (fun _ => k) (m.comp g) fun _ => x' := by
  obtain ⟨p, -, e⟩ := H.right (C.at_one k x)
  exact ⟨p (), e⟩

/-- **The arrow of `Φ` at a corner.** -/
noncomputable def arrow (k : K) : C.sys k ⟶ (SetSystem.pull m).obj (C'.sys k) where
  fn x := (H.exists_one k x).choose
  res {Δ₁ Δ₂ g g'} σ h x := by
    let τ : Map (Δ₂.stage Unit) (Δ₁.stage Unit) := ⟨σ, _root_.id⟩
    have e := H.res (C.at_one k x) τ h
    rw [eltVal_res τ h, (H.exists_one k x).choose_spec,
      eltVal_res τ (show (m.comp g).comp σ = m.comp g' by rw [World.Hom.assoc, h])] at e
    exact congrFun (eltVal_inj ((H.exists_one k _).choose_spec.symm.trans e)) ()
  bij {Δ₁} g := by
    constructor
    · intro x y e
      have e := congrArg
        (fun z => C'.eltVal (c := Δ₁.stage Unit) (fun _ => k) (m.comp g) fun _ => z)
        e
      dsimp only at e
      rw [← (H.exists_one k x).choose_spec, ← (H.exists_one k y).choose_spec] at e
      exact congrFun (eltVal_inj (H.inj (C.at_one k x) (C.at_one k y) e)) ()
    · intro y
      obtain ⟨_, ⟨p, -, rfl⟩, e⟩ := H.surj (c := Δ₁.stage Unit) (f := fun _ => k) (g := g)
        (C'.at_one k y)
      exact ⟨p (), congrFun (eltVal_inj ((H.exists_one k (p ())).choose_spec.symm.trans e)) ()⟩

/-- **The arrow sends the components of a value to the components of its image.** -/
theorem arrow_eq {f : c.corners → K} {g : World.Hom c.world (Δ.elems C.pt.2)}
    {p : ∀ k, (C.sys (f k)).el g} {p' : ∀ k, (C'.sys (f k)).el (m.comp g)}
    (hp : ∀ k l, (C.arrow (f k) (f l)).fn (p k) = p l)
    (e : Φ c f g (C.eltVal f g p) = C'.eltVal f (m.comp g) p') (k : c.corners) :
    (H.arrow (f k)).fn (p k) = p' k := by
  let τ : Map (c.world.stage Unit) c := ⟨.id _, fun _ => k⟩
  have h := H.res ⟨p, hp, rfl⟩ τ (World.Hom.comp_id g)
  rw [eltVal_res τ (World.Hom.comp_id g), e, eltVal_res τ (World.Hom.comp_id (m.comp g))] at h
  have h' : ∀ x, x = p k → Φ (c.world.stage Unit) (fun _ => f k) g
      (C.eltVal (c := c.world.stage Unit) (fun _ => f k) g fun _ => x) =
        C'.eltVal (c := c.world.stage Unit) (fun _ => f k) (m.comp g) fun _ => p' k := by
    rintro x rfl
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (fun q => Φ (c.world.stage Unit) (fun _ => f k) g
        (C.eltVal (c := c.world.stage Unit) (fun _ => f k) g q))
          (funext fun _ => ((C.sys (f k)).res_id _ _).symm)
    · exact congrArg (C'.eltVal (c := c.world.stage Unit) (fun _ => f k) (m.comp g))
        (funext fun _ => (C'.sys (f k)).res_id _ _)
  exact congrFun (eltVal_inj ((H.exists_one (f k) (p k)).choose_spec.symm.trans (h' _ rfl))) ()

/-- **The arrows at two corners fit together.** -/
theorem arrow_comp [Nonempty K] (k l : K) : C.arrow k l ≫ H.arrow l =
    H.arrow k ≫ (SetSystem.pull m).map (C'.arrow k l) := by
  refine SetSystem.hom_ext fun {Δ₁ g} x => ?_
  let p : ∀ j : K, (C.sys j).el g := fun j => (C.arrow k j).fn x
  have hp : ∀ i j, (C.arrow i j).fn (p i) = p j := fun i j => C.arrow_comp _ _ _ _
  obtain ⟨p', hp', e⟩ := H.right (c := Δ₁.stage K) (f := _root_.id) (g := g) ⟨p, hp, rfl⟩
  have h := H.arrow_eq (c := Δ₁.stage K) (f := _root_.id) hp e
  have hk : (H.arrow k).fn x = p' k := by
    rw [← show p k = x from C.arrow_self k x]; exact h k
  change (H.arrow l).fn (p l) = (C'.arrow k l).fn ((H.arrow k).fn x)
  rw [hk]; exact (h l).trans (hp' k l).symm

omit H

/-! ## The link between two such functions -/

/-- The corners `f k`, with two copies of each. -/
def both (f : c.corners → K) : c.sq.corners → K × Bool := fun k => (f k.1, k.2)

/-- The arrows of `Z` send the values of `Φ` to the values of `Φ'`. -/
def Sends (C : Points Δ K) (Z : Points Δ (K × Bool))
    (m : World.Hom (Δ.elems C.pt.2) (Δ.elems Z.pt.2))
    (Φ Φ' : ∀ c : Stage S, (c.corners → K) → World.Hom c.world (Δ.elems C.pt.2) → Value c →
      Value c) : Prop :=
  ∀ {c : Stage S} {f : c.corners → K} {g : World.Hom c.world (Δ.elems C.pt.2)} {v : Value c}
    {e : Value c.sq}, C.At f g v → Z.At (c := c.sq) (both f) (m.comp g) e →
      e.res (c.side false) = Φ c f g v → e.res (c.side true) = Φ' c f g v

variable {Z : Points Δ (K × Bool)} {m : World.Hom (Δ.elems C.pt.2) (Δ.elems Z.pt.2)}
  {Φ' : ∀ c : Stage S, (c.corners → K) → World.Hom c.world (Δ.elems C.pt.2) → Value c → Value c}

/-- The sides of a value. -/
theorem eltVal_side {f : c.corners → K} {g : World.Hom c.world (Δ.elems Z.pt.2)}
    (p : ∀ k, (Z.sys (both f k)).el g) (i : Bool) :
    (Z.eltVal (c := c.sq) (both f) g p).res (c.side i) =
      (Z.along fun k => (k, i)).eltVal f g fun k => p (k, i) := by
  refine (eltVal_res (c := c.sq) (c.side i) (World.Hom.comp_id g)).trans ?_
  refine congrArg ((Z.along fun k => (k, i)).eltVal f g) (funext fun k => ?_)
  exact (Z.sys (f k, i)).res_id _ _

theorem sends_iff [Nonempty K] (H : IsElMap C (Z.along fun k => (k, false)) m Φ)
    (H' : IsElMap C (Z.along fun k => (k, true)) m Φ') : Sends C Z m Φ Φ' ↔
      ∀ k, H.arrow k ≫ (SetSystem.pull m).map (Z.arrow (k, false) (k, true)) = H'.arrow k := by
  constructor
  · intro s k
    refine SetSystem.hom_ext fun {Δ₁ g} x => ?_
    obtain ⟨x₀, e₀⟩ := H.exists_one k x
    obtain ⟨x₁, e₁⟩ := H'.exists_one k x
    have a₀ := H.arrow_eq (c := Δ₁.stage Unit) (f := fun _ => k) (p := fun _ => x)
      (fun _ _ => C.arrow_self k x) e₀ ()
    have a₁ := H'.arrow_eq (c := Δ₁.stage Unit) (f := fun _ => k) (p := fun _ => x)
      (fun _ _ => C.arrow_self k x) e₁ ()
    let q : ∀ j : Unit × Bool, (Z.sys (k, j.2)).el (m.comp g) := fun j =>
      (Z.arrow (k, false) (k, j.2)).fn x₀
    have r := s (c := Δ₁.stage Unit) (f := fun _ => k) (C.at_one k x)
      (e := Z.eltVal (c := (Δ₁.stage Unit).sq) (both fun _ => k) (m.comp g) q)
      ⟨q, fun i j => Z.arrow_comp _ _ _ _, rfl⟩ (by
        refine (eltVal_side (c := Δ₁.stage Unit) (f := fun _ => k) q false).trans
          (Eq.trans ?_ e₀.symm)
        exact congrArg ((Z.along fun k => (k, false)).eltVal _ _) (funext fun _ =>
          Z.arrow_self _ x₀))
    have r := (eltVal_side (c := Δ₁.stage Unit) (f := fun _ => k) q true).symm.trans (r.trans e₁)
    have r : (Z.arrow (k, false) (k, true)).fn x₀ = x₁ := congrFun (eltVal_inj r) ()
    change (Z.arrow (k, false) (k, true)).fn ((H.arrow k).fn x) = (H'.arrow k).fn x
    exact (congrArg _ a₀).trans (r.trans a₁.symm)
  · rintro s c f g v _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ e
    obtain ⟨p', hp', e'⟩ := H'.right ⟨p, hp, rfl⟩
    rw [e']
    have e := (eltVal_side q false).symm.trans e
    refine (eltVal_side q true).trans (congrArg _ (funext fun k => ?_))
    have a₀ := H.arrow_eq hp e.symm k
    have a₁ := H'.arrow_eq hp e' k
    have := congrArg (fun φ : C.sys (f k) ⟶ _ => SetSystem.Arrow.fn φ (p k)) (s (f k))
    exact (hq (k, false) (k, true)).symm.trans ((congrArg _ a₀.symm).trans (this.trans a₁))

theorem congr {C₁ C₂ : Points Δ K} (e : C₁ = C₂) {m₁ : World.Hom (Δ.elems C.pt.2) (Δ.elems C₁.pt.2)}
    {m₂ : World.Hom (Δ.elems C.pt.2) (Δ.elems C₂.pt.2)} (em : m₁.sub = m₂.sub)
    (H : IsElMap C C₁ m₁ Φ) : IsElMap C C₂ m₂ Φ := by
  subst e; obtain rfl := World.Hom.ext em; exact H

/-- The arrow at a corner depends only on the set at this corner. -/
theorem arrow_congr {C₁ : Points Δ K} {n nc} {m : World.Hom (Δ.elems C.pt.2) (Δ.elems C₁.pt.2)}
    (H : IsElMap C C₁ m Φ) (H' : IsElMap C ⟨C₁.pt, C₁.obj, n, nc⟩ m Φ) (k : K) :
    H.arrow k = H'.arrow k := by
  refine SetSystem.hom_ext fun {Δ₁ g} x => ?_
  obtain ⟨x', e⟩ := H.exists_one k x
  exact (H.arrow_eq (c := Δ₁.stage Unit) (f := fun _ => k) (p := fun _ => x)
    (fun _ _ => C.arrow_self k x) e ()).trans
      (H'.arrow_eq (c := Δ₁.stage Unit) (f := fun _ => k) (p := fun _ => x)
        (fun _ _ => C.arrow_self k x) e ()).symm

/-- **There is at most one link.** -/
theorem cyl_unique [Nonempty K] [(SetSystem.pull.{u, max u 1} m).IsEquivalence]
    {Z' : Points Δ (K × Bool)} (ep : Z'.pt = Z.pt)
    {m' : World.Hom (Δ.elems C.pt.2) (Δ.elems Z'.pt.2)} (em : m'.sub = m.sub)
    (H : IsElMap C (Z.along fun k => (k, false)) m Φ)
    (H' : IsElMap C (Z.along fun k => (k, true)) m Φ')
    (e₀ : Z'.along (fun k => (k, false)) = Z.along fun k => (k, false))
    (e₁ : Z'.along (fun k => (k, true)) = Z.along fun k => (k, true))
    (s : Sends C Z m Φ Φ') (s' : Sends C Z' m' Φ Φ') : Z' = Z := by
  have ho : ∀ k, HEq (Z'.obj k) (Z.obj k) := by
    rintro ⟨k, _ | _⟩
    · exact obj_heq e₀ k
    · exact obj_heq e₁ k
  have K₀ := H.congr e₀.symm (m₂ := m') em.symm
  have K₁ := H'.congr e₁.symm (m₂ := m') em.symm
  refine cyl_ext e₁ ep (fun k => ho _) fun k => ?_
  obtain ⟨p, o, n, nc⟩ := Z
  obtain ⟨p', o', n', nc'⟩ := Z'
  dsimp only at ep ho
  subst ep
  obtain rfl : o' = o := funext fun k => eq_of_heq (ho k)
  obtain rfl : m' = m := World.Hom.ext em
  have t := (sends_iff H H').1 s k
  have t' := (sends_iff K₀ K₁).1 s' k
  have t' := (congrArg (· ≫ (SetSystem.pull m').map (n' (k, false) (k, true)))
    (H.arrow_congr K₀ k)).trans (t'.trans (H'.arrow_congr K₁ k).symm)
  exact heq_of_eq ((SetSystem.pull m').map_injective
    ((cancel_epi (H.arrow k)).1 (t'.trans t.symm)))

/-- A square commutes if its image under a faithful functor does, up to isomorphisms. -/
theorem square_of_map {𝒞 : Type*} {𝒟 : Type*} [Category 𝒞] [Category 𝒟] (P : 𝒞 ⥤ 𝒟)
    [P.Faithful] {x y : 𝒟} {o₁ o₂ o₁' o₂' : 𝒞} {a : x ⟶ y} {hk : x ⟶ P.obj o₁} [IsIso hk]
    {hl : y ⟶ P.obj o₂} {n : o₁ ⟶ o₂} {χk : o₁ ⟶ o₁'} {χl : o₂ ⟶ o₂'} {n' : o₁' ⟶ o₂'}
    {hk' : x ⟶ P.obj o₁'} {hl' : y ⟶ P.obj o₂'} (e : hk ≫ P.map χk = hk')
    (e' : hl ≫ P.map χl = hl') (h : a ≫ hl = hk ≫ P.map n) (h' : a ≫ hl' = hk' ≫ P.map n') :
    χk ≫ n' = n ≫ χl := by
  subst e e'
  refine P.map_injective ((cancel_epi hk).1 ?_)
  rw [P.map_comp, P.map_comp, ← Category.assoc, ← h', ← Category.assoc, h, Category.assoc]

/-- **There is a link.** -/
theorem exists_cyl [Nonempty K] {C₁ : Points Δ K} {o n nc}
    {m : World.Hom (Δ.elems C.pt.2) (Δ.elems C₁.pt.2)}
    [(SetSystem.pull.{u, max u 1} m).IsEquivalence]
    (H : IsElMap C ⟨C₁.pt, o, n, nc⟩ m Φ) (H' : IsElMap C C₁ m Φ') :
    ∃ Z : Points Δ (K × Bool), (Z.along fun k => (k, false)) =
      ⟨C₁.pt, o, n, nc⟩ ∧ (Z.along fun k => (k, true)) = C₁ ∧
        ∀ m' : World.Hom (Δ.elems C.pt.2) (Δ.elems Z.pt.2), m'.sub = m.sub → Sends C Z m' Φ Φ' := by
  let P := SetSystem.pull.{u, max u 1} m
  let χ : ∀ k, o k ⟶ C₁.obj k := fun k => P.preimage (inv (H.arrow k) ≫ H'.arrow k)
  have hχ : ∀ k, H.arrow k ≫ P.map (χ k) = H'.arrow k := fun k => by
    exact (congrArg (H.arrow k ≫ ·) (P.map_preimage _)).trans (IsIso.hom_inv_id_assoc _ _)
  let Z : Points Δ (K × Bool) := .cyl C₁.obj o C₁.map C₁.map_comp χ
  have e₁ : (Z.along fun k => (k, true)) = C₁ := cyl_end _ _ _ _ _
  have e₀ : (Z.along fun k => (k, false)) = ⟨C₁.pt, o, n, nc⟩ := by
    refine Corners.ext' rfl (fun _ => HEq.rfl) fun k l => heq_of_eq ?_
    change χ k ≫ C₁.map k l ≫ inv (χ l) = n k l
    rw [← Category.assoc, IsIso.comp_inv_eq]
    exact square_of_map P (hχ k) (hχ l) (H.arrow_comp k l) (H'.arrow_comp k l)
  have K₀ := H.congr e₀.symm (m₂ := m) rfl
  have K₁ := H'.congr e₁.symm (m₂ := m) rfl
  have key : Sends C Z m Φ Φ' := by
    refine (sends_iff K₀ K₁).2 fun k => ?_
    refine (congrArg (· ≫ _) (H.arrow_congr K₀ k).symm).trans (Eq.trans ?_ (H'.arrow_congr K₁ k))
    exact (congrArg (fun φ => H.arrow k ≫ P.map φ) (cyl_map _ _ _ C₁.map_comp _ k)).trans (hχ k)
  exact ⟨Z, e₀, e₁, fun m' em => (show m = m' from (World.Hom.ext em).symm) ▸ key⟩

end IsElMap

end ComputationalPaths.DependentPath
