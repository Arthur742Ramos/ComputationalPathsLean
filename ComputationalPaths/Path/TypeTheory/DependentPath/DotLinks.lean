/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.PushPoint
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeLemmas

/-!
# Links between data of one point

A link between two values of the same point of the base consists of one arrow at each corner.  This
file makes that precise, so that equations between links become equations between arrows.

* `Net a K`: data of the point `a` at the corners `K`, with compatible arrows between them.
* `Net.Link N N'`: an arrow from `N` to `N'` at each corner, natural in the corner.
* `Net.Link.dots`: a link as data at two copies of the corners.  All such data have this form
  (`Net.exists_link`).
* `Net.Link.value_comp`, `Net.Link.value_flip`, `Net.Link.value_refl`: composition, reversal and
  the constant links, in terms of arrows.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Δ Δ' : World S X.rel} {K : Type}

/-- Data of the point `a` at the corners `K`, with compatible arrows between them. -/
@[ext] structure Net (a : PointOf Δ .base) (K : Type) where
  /-- The data. -/
  obj : K → (baseData S).Fib a
  /-- The arrows. -/
  map : ∀ k l, obj k ⟶ obj l
  /-- The arrows are compatible. -/
  map_comp : ∀ k l n, map k l ≫ map l n = map k n

namespace Net

variable {a : PointOf Δ .base}

/-- The data, together with their point. -/
noncomputable def dots (N : Net a K) : Spots Δ K := ⟨a, N.obj, N.map, N.map_comp⟩

/-- All data are of this form. -/
noncomputable def _root_.ComputationalPaths.DependentPath.Corners.net (D : Spots Δ K) :
    Net D.pt K :=
  ⟨D.obj, D.map, D.map_comp⟩

theorem _root_.ComputationalPaths.DependentPath.Corners.net_dots (D : Spots Δ K) :
    D.net.dots = D := rfl

@[deprecated (since := "2026-12-26")]
alias _root_.ComputationalPaths.DependentPath.Dots.net := Corners.net

@[deprecated (since := "2026-12-26")]
alias _root_.ComputationalPaths.DependentPath.Dots.net_dots := Corners.net_dots

theorem map_self (N : Net a K) (k : K) : N.map k k = 𝟙 _ := N.dots.map_self k

theorem dots_injective {N N' : Net a K} (h : N.dots = N'.dots) : N = N' := by
  cases N; cases N'
  simp only [dots, Corners.mk.injEq, heq_eq_eq, true_and] at h
  exact Net.ext h.1 h.2

/-- An arrow from `N` to `N'` at each corner. -/
@[ext] structure Link (N N' : Net a K) where
  /-- The arrows. -/
  arr : ∀ k, N.obj k ⟶ N'.obj k
  /-- They are natural. -/
  nat : ∀ k l, N.map k l ≫ arr l = arr k ≫ N'.map k l

namespace Link

variable {N N' N'' : Net a K}

/-- The constant link. -/
noncomputable def refl (N : Net a K) : Link N N := ⟨fun _ => 𝟙 _, fun _ _ => by simp⟩

/-- The composite of two links. -/
noncomputable def comp (l : Link N N') (l' : Link N' N'') : Link N N'' :=
  ⟨fun k => l.arr k ≫ l'.arr k, fun k n => by
    rw [← Category.assoc, l.nat, Category.assoc, l'.nat, Category.assoc]⟩

/-- The link in the other direction. -/
noncomputable def inv (l : Link N N') : Link N' N :=
  ⟨fun k => CategoryTheory.inv (l.arr k), fun k n => by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, l.nat]⟩

theorem inv_comp (l : Link N N') : l.inv.comp l = refl N' :=
  Link.ext (funext fun _ => IsIso.inv_hom_id _)

theorem comp_assoc {N₃ : Net a K} (l : Link N N') (l' : Link N' N'') (l'' : Link N'' N₃) :
    (l.comp l').comp l'' = l.comp (l'.comp l'') := Link.ext (funext fun _ => Category.assoc _ _ _)

theorem refl_comp (l : Link N N') : (refl N).comp l = l :=
  Link.ext (funext fun _ => Category.id_comp _)

theorem comp_refl (l : Link N N') : l.comp (refl N') = l :=
  Link.ext (funext fun _ => Category.comp_id _)

theorem comp_left_cancel {l : Link N N'} {m m' : Link N' N''} (h : l.comp m = l.comp m') :
    m = m' := by
  have := congrArg l.inv.comp h
  rwa [← comp_assoc, ← comp_assoc, inv_comp, refl_comp, refl_comp] at this

theorem comp_right_cancel {l l' : Link N N'} {m : Link N' N''} (h : l.comp m = l'.comp m) :
    l = l' :=
  Link.ext (funext fun k => (cancel_mono (m.arr k)).1 (congrArg (fun n => n.arr k) h))

/-- The link, as data at two copies of the corners. -/
noncomputable def dots (l : Link N N') : Spots Δ (K × Bool) :=
  .cyl N'.obj N.obj N'.map N'.map_comp l.arr

theorem dots_end (l : Link N N') : l.dots.along (fun k => (k, true)) = N'.dots :=
  Corners.cyl_end _ _ _ _ _

theorem dots_start (l : Link N N') : l.dots.along (fun k => (k, false)) = N.dots := by
  refine Corners.ext' rfl (fun _ => HEq.rfl) fun k n => heq_of_eq ?_
  change l.arr k ≫ N'.map k n ≫ CategoryTheory.inv (l.arr n) = N.map k n
  rw [← Category.assoc, IsIso.comp_inv_eq, l.nat]

theorem dots_map (l : Link N N') (k : K) : l.dots.map (k, false) (k, true) = l.arr k :=
  Corners.cyl_map _ _ _ _ _ _

theorem dots_injective {l l' : Link N N'} (h : l.dots = l'.dots) : l = l' :=
  Link.ext (funext fun k => by
    have := eq_of_heq (Corners.map_heq h (k, false) (k, true))
    rwa [dots_map, dots_map] at this)

/-- Data at two copies of the corners are the data of a link, if the arrows are the same. -/
theorem dots_eq {l : Link N N'} {E : Spots Δ (K × Bool)}
    (h : E.along (fun k => (k, false)) = N.dots) (h' : E.along (fun k => (k, true)) = N'.dots)
    (e : ∀ k, HEq (E.map (k, false) (k, true)) (l.arr k)) : E = l.dots := by
  refine Corners.cyl_ext (h'.trans l.dots_end.symm) (by have := congrArg Corners.pt h; exact this)
    (fun k => Corners.obj_heq h k) fun k => (e k).trans (heq_of_eq (l.dots_map k).symm)

end Link

/-- **All data at two copies of the corners come from a link.** -/
theorem exists_link (E : Spots Δ (K × Bool)) : ∃ (N N' : Net E.pt K) (l : Link N N'),
    E = l.dots ∧ N.dots = E.along (fun k => (k, false)) ∧
      N'.dots = E.along fun k => (k, true) :=
  ⟨(E.along fun k => (k, false)).net, (E.along fun k => (k, true)).net,
    ⟨fun k => E.map (k, false) (k, true), fun _ _ => (E.map_comp _ _ _).trans
      (E.map_comp _ _ _).symm⟩, Link.dots_eq rfl rfl fun _ => HEq.rfl, rfl, rfl⟩

/-- Data at two copies of the corners with given sides come from a link between these. -/
theorem exists_link_of {N N' : Net a K} {E : Spots Δ (K × Bool)}
    (h : E.along (fun k => (k, false)) = N.dots) (h' : E.along (fun k => (k, true)) = N'.dots) :
    ∃ l : Link N N', E = l.dots := by
  obtain ⟨p, o, m, mc⟩ := E
  obtain rfl : p = a := congrArg Corners.pt h
  obtain ⟨n, i, ic⟩ := N
  obtain ⟨n', i', ic'⟩ := N'
  have h₁ := h
  have h₂ := h'
  simp only [Corners.along, dots, Corners.mk.injEq, heq_eq_eq, true_and] at h₁ h₂
  obtain ⟨rfl, -⟩ := h₁
  obtain ⟨rfl, -⟩ := h₂
  have e := dots_injective (N := ⟨fun k => o (k, false), fun k l => m (k, false) (l, false),
    fun _ _ _ => mc _ _ _⟩) (N' := ⟨_, i, ic⟩) h
  have e' := dots_injective (N := ⟨fun k => o (k, true), fun k l => m (k, true) (l, true),
    fun _ _ _ => mc _ _ _⟩) (N' := ⟨_, i', ic'⟩) h'
  simp only [Net.mk.injEq, heq_eq_eq, true_and] at e e'
  subst e e'
  exact ⟨⟨fun k => m (k, false) (k, true), fun _ _ => (mc _ _ _).trans (mc _ _ _).symm⟩,
    Link.dots_eq rfl rfl fun _ => HEq.rfl⟩

/-! ## Links as values -/

/-- The object of three composable data at a corner. -/
def triObj (N N' N'' : Net a K) (x : K × Three) : (baseData S).Fib a := match x with
  | (k, .mid) => N.obj k
  | (k, .end) => N'.obj k
  | (k, .far) => N''.obj k

/-- The arrow from there to the last object. -/
noncomputable def triTo {N N' N'' : Net a K} (l : Link N N')
    (l' : Link N' N'') : (x : K × Three) → (triObj N N' N'' x ⟶ N''.obj x.1)
  | (k, .mid) => l.arr k ≫ l'.arr k
  | (k, .end) => l'.arr k
  | (_, .far) => 𝟙 _

section Value

variable {c : Stage S} {a : PointOf c.world .base} {N N' N'' : Net a c.corners}

/-- The value of data. -/
noncomputable abbrev value (N : Net a c.corners) : Value c := .dots N.dots

/-- The value of a link. -/
noncomputable abbrev Link.value (l : Link N N') : Value c.sq := .dots l.dots

theorem Link.value_side (l : Link N N') (e : Bool) :
    l.value.res (c.side e) = bif e then N'.value else N.value := by
  rw [Link.value, Value.res_dots_side]
  cases e
  · exact congrArg Value.dots l.dots_start
  · exact congrArg Value.dots l.dots_end

/-- Every link with the right sides is of this form. -/
theorem exists_link_value {z : Value c.sq} (h : z.res (c.side false) = N.value)
    (h' : z.res (c.side true) = N'.value) : ∃ l : Link N N', z = l.value := by
  obtain ⟨E, rfl⟩ : ∃ E, z = .dots E := Value.eq_dots (congrArg Value.shape h)
  obtain ⟨l, e⟩ := exists_link_of
    (Value.dots.inj ((Value.res_dots_side (c := c) false E).symm.trans h))
    (Value.dots.inj ((Value.res_dots_side (c := c) true E).symm.trans h'))
  exact ⟨l, congrArg Value.dots e⟩

theorem Link.value_injective {l l' : Link N N'} (h : l.value = l'.value) : l = l' :=
  dots_injective (Value.dots.inj h)

theorem Link.value_refl (N : Net a c.corners) : (refl N).value = N.value.res c.pr := by
  refine ((Value.res_dots_part Prod.fst N.dots).trans (congrArg Value.dots ?_)).symm
  exact Link.dots_eq rfl rfl fun k => heq_of_eq (N.map_self k)

theorem Link.value_flip (l : Link N N') : l.value.flip = l.inv.value := by
  refine (Value.res_dots_part (c := c.sq) (fun x => (x.1, bif x.2 then false else true))
    l.dots).trans (congrArg Value.dots (Link.dots_eq ?_ ?_ fun k => heq_of_eq ?_))
  · exact l.dots_end
  · exact l.dots_start
  · refine Eq.symm (IsIso.inv_eq_of_hom_inv_id (f := l.arr k)
      (g := l.dots.map (k, true) (k, false)) ?_)
    rw [← l.dots_map k]; exact (l.dots.map_comp _ _ _).trans (l.dots.map_self _)

/-- The composite of two links between data of the point `a`. -/
noncomputable def _root_.ComputationalPaths.DependentPath.Value.compAt (x : Value c.sq)
    (a : Tm S) (y : Value c.sq) : Value c.sq := (Code.base : Code c.tri).comp a x y

/-- **Composition of links is composition of arrows.** -/
theorem Link.value_comp (l : Link N N') (l' : Link N' N'') :
    l.value.compAt a.1 l'.value = (l.comp l').value := by
  let G : Spots c.world (c.corners × Three) := ⟨a, triObj N N' N'', fun x y =>
    triTo l l' x ≫ N''.map x.1 y.1 ≫ CategoryTheory.inv (triTo l l' y), fun x y z => by
      simp only [Category.assoc, IsIso.inv_hom_id_assoc]
      rw [← N''.map_comp x.1 y.1 z.1, Category.assoc]⟩
  refine (Code.Good.nice (T := (Code.base : Code c.tri)) trivial).comp_eq
    ⟨.dots G, ⟨G, rfl, rfl⟩, ?_, ?_, ?_⟩
  · refine (Value.res_dots_part (c := c.tri) _ G).trans (congrArg Value.dots
      (Link.dots_eq ?_ ?_ fun k => heq_of_eq ?_))
    · refine Corners.ext' rfl (fun _ => HEq.rfl) fun k n => heq_of_eq ?_
      change (l.arr k ≫ l'.arr k) ≫ N''.map k n ≫
        CategoryTheory.inv (l.arr n ≫ l'.arr n) = N.map k n
      rw [← Category.assoc, IsIso.comp_inv_eq, Category.assoc, ← l'.nat, ← Category.assoc, ← l.nat,
        Category.assoc]
    · refine Corners.ext' rfl (fun _ => HEq.rfl) fun k n => heq_of_eq ?_
      change l'.arr k ≫ N''.map k n ≫ CategoryTheory.inv (l'.arr n) = N'.map k n
      rw [← Category.assoc, IsIso.comp_inv_eq, ← l'.nat]
    · change (l.arr k ≫ l'.arr k) ≫ N''.map k k ≫ CategoryTheory.inv (l'.arr k) = l.arr k
      rw [N''.map_self]; simp
  · refine (Value.res_dots_part (c := c.tri) _ G).trans (congrArg Value.dots
      (Link.dots_eq ?_ ?_ fun k => heq_of_eq ?_))
    · refine Corners.ext' rfl (fun _ => HEq.rfl) fun k n => heq_of_eq ?_
      change l'.arr k ≫ N''.map k n ≫ CategoryTheory.inv (l'.arr n) = N'.map k n
      rw [← Category.assoc, IsIso.comp_inv_eq, ← l'.nat]
    · refine Corners.ext' rfl (fun _ => HEq.rfl) fun k n => heq_of_eq ?_
      change 𝟙 _ ≫ N''.map k n ≫ CategoryTheory.inv (𝟙 _) = N''.map k n
      simp
    · change l'.arr k ≫ N''.map k k ≫ CategoryTheory.inv (𝟙 _) = l'.arr k
      rw [N''.map_self]; simp
  · refine (Value.res_dots_part (c := c.tri) _ G).trans (congrArg Value.dots
      (Link.dots_eq ?_ ?_ fun k => heq_of_eq ?_))
    · refine Corners.ext' rfl (fun _ => HEq.rfl) fun k n => heq_of_eq ?_
      change (l.arr k ≫ l'.arr k) ≫ N''.map k n ≫
        CategoryTheory.inv (l.arr n ≫ l'.arr n) = N.map k n
      rw [← Category.assoc, IsIso.comp_inv_eq, Category.assoc, ← l'.nat, ← Category.assoc, ← l.nat,
        Category.assoc]
    · refine Corners.ext' rfl (fun _ => HEq.rfl) fun k n => heq_of_eq ?_
      change 𝟙 _ ≫ N''.map k n ≫ CategoryTheory.inv (𝟙 _) = N''.map k n
      simp
    · change (l.arr k ≫ l'.arr k) ≫ N''.map k k ≫ CategoryTheory.inv (𝟙 _) = l.arr k ≫ l'.arr k
      rw [N''.map_self]; simp

end Value

end Net

end ComputationalPaths.DependentPath
