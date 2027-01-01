/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.SmallGroupoids
import ComputationalPaths.Path.TypeTheory.PiExponentials

/-!
# A Pi-type that the torsion groupoids lack

In the path category of the small torsion groupoids (`TorsionGroupoids.lean`) every two objects have
an ordinary homotopy exponential, but not every two fibrations have an ordinary homotopy Pi-type.
`PiExponentials.lean` proves this with the theorem that ordinary Pi-types are strong if all of them
exist.  Here is one that is missing, with a direct proof: the product of the constant family `loops`
over the paths in `loops` that start at its object (`not_isPi_pathsFrom`).  The arrows of `loops`
are the roots of unity.

The proof is short.  Suppose that the Pi-type `E` exists.  Over an object `y` of `loops` and a path
`p` to `y`, take the two constant families with the values `∗` and `y`.  They come from two sections
of `E`, and they are isomorphic, by `p`.  So the sections are isomorphic.  At `y = ∗` this gives a
loop in `E`, of some finite order `m`.  Its value at `p` is `c * p` for a constant `c`, because the
isomorphism is natural.  So `(c * p) ^ m = 1` for every root of unity `p`, also for `p = 1`, and
then `p ^ m = 1`.  But the orders of the roots of unity are not bounded.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace TorsionGroupoid

/-- Homotopic maps over a base are connected by a vertical transformation. -/
theorem exists_vertical_of_ho {K Y Z : TorsionGroupoid} {p : Y ⟶ Z} [IsFib p] {F G : K ⟶ Y}
    (h : Ho p F G) : ∃ ζ : Quiver.Hom (V := K.of ⥤ Y.of) F G, Vertical p ζ := by
  obtain ⟨H, rfl, rfl⟩ := h
  obtain ⟨θ, hθ⟩ := exists_vertical (p := p) (r := Pa.r p) (s := Pa.s p) (t := Pa.t p)
    (IsWeq.out (w := Pa.r p)) (Pa.r_s p) (Pa.r_t p) (Pa.s_p p)
  exact ⟨Functor.whiskerLeft (C := K.of) (D := (Pa p).of) H θ,
    hθ.whiskerLeft (L := K.of) (K := (Pa p).of) H⟩

/-! ## The paths from a point -/

variable (A : TorsionGroupoid) (x : A.of)

noncomputable instance : Groupoid (Under x) := .ofIsIso fun {a b} (f : a ⟶ b) =>
  (Under.isoMk (asIso f.right) (Under.w f)).isIso_hom

/-- The arrows of `A` that start at `x`. -/
noncomputable def pathsFrom : TorsionGroupoid :=
  ⟨Under x, A.torsion.of_faithful (Under.forget x), A.comm.of_faithful (Under.forget x)⟩

/-- The end of a path. -/
def pathsEnd : pathsFrom A x ⟶ A := Under.forget x

instance : IsFib (pathsEnd A x) :=
  ⟨fun (k : Under x) _ g => ⟨Under.mk (k.hom ≫ g), Under.homMk g rfl, rfl⟩⟩

end TorsionGroupoid

namespace MissingPi

open TorsionGroupoid

/-- The object of `loops`. -/
abbrev star : loops.of := SingleObj.star Roots

/-- The paths in `loops` from its object. -/
noncomputable abbrev Paths : TorsionGroupoid := pathsFrom loops star

/-- A root of unity, as a path. -/
abbrev path (p : Roots) : Paths.of := Under.mk (Y := star) (show star ⟶ star from p)

/-- The end of a path. -/
noncomputable abbrev pathEnd : Paths ⟶ loops := pathsEnd loops star

section

variable {E : TorsionGroupoid} {e : E ⟶ loops} [IsFib e]

section

variable {T : TorsionGroupoid} (d : T ⟶ loops)

/-- The strict pullback of `d` and the end of a path. -/
noncomputable abbrev Strict : TorsionGroupoid := TorsionGroupoid.pullback d pathEnd

/-- The first projection. -/
noncomputable def pr₁ : Strict d ⟶ T := Pb.π₁ d pathEnd

/-- The second projection. -/
noncomputable def pr₂ : Strict d ⟶ Paths := Pb.π₂ d pathEnd

theorem pr_w : pr₁ d ≫ d = pr₂ d ≫ pathEnd := Pb.w d pathEnd

/-- From the strict pullback to the chosen one. -/
noncomputable def toChosen : Strict d ⟶ Fp d pathEnd := Fp.lift (pr₁ d) (pr₂ d) (pr_w d)

@[reassoc (attr := simp)] theorem toChosen_fst : toChosen d ≫ Fp.fst d pathEnd = pr₁ d :=
  Fp.lift_fst _ _ _

@[reassoc (attr := simp)] theorem toChosen_snd : toChosen d ≫ Fp.snd d pathEnd = pr₂ d :=
  Fp.lift_snd _ _ _

end

/-- The second component of an evaluation, on the strict pullback. -/
noncomputable def evalSnd (ε : Fp e pathEnd ⟶ Paths ⊗ loops) : Strict e ⟶ loops :=
  toChosen e ≫ ε ≫ snd Paths loops

/-- The pairs of an end point and a value. -/
abbrev Ends : TorsionGroupoid := loops ⊗ loops

/-- The constant family with the value `v`, over the end points `y` and the paths `p` to `y`. -/
noncomputable def constants : Fp (fst loops loops) pathEnd ⟶ Paths ⊗ loops :=
  lift (Fp.snd _ _) (Fp.fst _ _ ≫ snd loops loops)

/-- Apply `a` to the first component of a pullback. -/
noncomputable def onFst (a : Ends ⟶ E) (h : a ≫ e = fst loops loops) :
    Strict (fst loops loops) ⟶ Strict e :=
  Pb.lift (pr₁ (fst loops loops) ≫ a) (pr₂ _) ((congrArg (pr₁ _ ≫ ·) h).trans (pr_w _))

/-- The two sections: the end point `y`, with the value `∗` or with the value `y`. -/
def sectionStar : loops ⟶ Ends := lift (𝟙 loops) ((Functor.const loops.of).obj star)

/-- See `sectionStar`. -/
def sectionEnd : loops ⟶ Ends := lift (𝟙 loops) (𝟙 loops)

variable {ε : Fp e pathEnd ⟶ Paths ⊗ loops}

omit [IsFib e] in
theorem onFst_evalSnd (a : Ends ⟶ E) (h : a ≫ e = fst loops loops) :
    onFst a h ≫ evalSnd ε = toChosen (fst loops loops) ≫
      valueAt ε (fst loops loops) a h ≫ snd Paths loops := by
  have h₁ : onFst a h ≫ pr₁ e = pr₁ (fst loops loops) ≫ a := rfl
  have h₂ : onFst a h ≫ pr₂ e = pr₂ (fst loops loops) := rfl
  simp only [evalSnd, valueAt, ← Category.assoc]
  congr 2
  exact Fp.ext (by simp [h₁]) (by simp [h₂])

/-- The arrows from the object of `loops` connect it to the end of each path. -/
theorem ho_paths : Ho (toUnit loops)
    ((Functor.const Paths.of).obj star : Paths ⟶ loops) pathEnd := by
  refine homotopic_iff_ho.1 ((homotopic_iff _ _).2 ⟨NatIso.ofComponents
    (fun p => asIso (C := loops.of) (X := star) (Y := star) (show star ⟶ star from Under.hom p))
    fun {p q} f => ?_⟩)
  exact (Category.id_comp _).trans (Under.w f).symm

/-- If the Pi-type exists, the two sections of it are isomorphic. -/
theorem exists_iso_sections (hε : IsPi e pathEnd (fst Paths loops) ε) :
    ∃ (a : Ends ⟶ E) (h : a ≫ e = fst loops loops),
      Nonempty (Iso (C := (Strict (fst loops loops)).of ⥤ loops.of) (onFst a h ≫ evalSnd ε)
        (pr₁ (fst loops loops) ≫ snd loops loops)) ∧
      ∃ ζ : Quiver.Hom (V := loops.of ⥤ E.of) (sectionStar ≫ a) (sectionEnd ≫ a), Vertical e ζ := by
  obtain ⟨a, h, k⟩ := hε.exists_lam (fst loops loops) constants (lift_fst _ _)
  refine ⟨a, h, ?_, ?_⟩
  · have k₁ := (k.post (p' := toUnit loops) (snd Paths loops) (toUnit Paths)
      (toUnit_unique _ _)).pre (toChosen (fst loops loops))
    rw [← onFst_evalSnd, constants, lift_snd, toChosen_fst_assoc] at k₁
    exact (homotopic_iff _ _).1 (homotopic_iff_ho.2 k₁)
  · refine exists_vertical_of_ho (hε.ext (𝟙 loops) _ _ (by simp [sectionStar, h])
      (by simp [sectionEnd, h]) ?_)
    have key : ∀ (s : loops ⟶ Ends) (hs : s ≫ fst loops loops = 𝟙 loops) (c : Paths ⟶ loops)
        (_ : pathEnd ≫ s ≫ snd loops loops = c) (l), Ho (fst Paths loops)
          (valueAt ε (𝟙 loops) (s ≫ a) l) (Fp.snd _ _ ≫ lift (𝟙 Paths) c) := by
      rintro s hs _ rfl l
      let m : Fp (𝟙 loops) pathEnd ⟶ Fp (fst loops loops) pathEnd :=
        Fp.lift (Fp.fst _ _ ≫ s) (Fp.snd _ _) (by rw [Category.assoc, hs, Fp.w])
      have e₁ : m ≫ valueAt ε (fst loops loops) a h = valueAt ε (𝟙 loops) (s ≫ a) l := by
        simp only [valueAt, ← Category.assoc]
        congr 1
        exact Fp.ext (by simp [m]) (by simp [m])
      have e₂ : m ≫ constants = Fp.snd _ _ ≫ lift (𝟙 Paths) (pathEnd ≫ s ≫ snd loops loops) := by
        have := Fp.w (𝟙 loops) pathEnd
        rw [Category.comp_id] at this
        ext
        · simp [m, constants]
        · simp [m, constants, this]
      have := k.pre m
      rwa [e₁, e₂] at this
    refine (key sectionStar (lift_fst _ _) ((Functor.const Paths.of).obj star) rfl _).trans
      (.trans ?_ (key sectionEnd (lift_fst _ _) pathEnd (by simp [sectionEnd]) _).symm)
    obtain ⟨c⟩ := ho_paths.cell
    exact (Cell.pull (isPullback_snd Paths loops) (by simp) (lift_snd _ _) (lift_snd _ _)
      c).ho.pre _

end

end MissingPi

open MissingPi TorsionGroupoid

/-- **The product of the constant family `loops` over the paths from a point does not exist**, as an
ordinary homotopy Pi-type. -/
theorem not_isPi_pathsFrom {E : TorsionGroupoid} {e : E ⟶ loops} [IsFib e]
    {ε : Fp e (pathsEnd loops star) ⟶ pathsFrom loops star ⊗ loops} :
    ¬ IsPi e (pathsEnd loops star) (fst (pathsFrom loops star) loops) ε := by
  intro hε
  obtain ⟨a, h, ⟨θ⟩, ζ, hζ⟩ := exists_iso_sections hε
  let V : Pb e pathEnd ⥤ SingleObj Roots := evalSnd ε
  let z : E.of := Functor.obj a (star, star)
  let q (p : Roots) : Pb e pathEnd := ⟨z, path p, rfl⟩
  -- the loop and its values
  let X : z ⟶ z := ζ.app star
  have hX : CategoryTheory.Functor.map (C := E.of) (D := loops.of) e X = 𝟙 star := by
    obtain ⟨_, k⟩ := hζ star; exact k
  let L (p : Roots) : End (q p) := .of ⟨(X, 𝟙 _), by
    refine (Category.comp_id _).trans (hX.trans ?_)
    exact ((Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)).symm⟩
  let ρ (p : Roots) : Roots := V.map (L p).asHom
  obtain ⟨m, hm, hXm⟩ := isOfFinOrder_iff_pow_eq_one.1 (E.torsion z (End.of X))
  have hρ : ∀ p, ρ p ^ m = 1 := by
    intro p
    have h₁ : L p ^ m = 1 := End.ext (Subtype.ext (Prod.ext
      (congrArg End.asHom ((map_pow ((Pb.π₁ e pathEnd).mapEnd (q p)) (L p) m).trans hXm))
      (congrArg End.asHom ((map_pow ((Pb.π₂ e pathEnd).mapEnd (q p)) (L p) m).trans (one_pow m)))))
    let toRoots : End (V.obj (q p)) →* Roots :=
      { toFun := End.asHom
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let Φ := toRoots.comp (V.mapEnd (q p))
    exact ((map_pow Φ (L p) m).symm.trans (congrArg Φ h₁)).trans (map_one Φ)
  have key : ∀ p, ρ p = p * ρ 1 := by
    intro p
    let w : path 1 ⟶ path p := Under.homMk (show star ⟶ star from p) (mul_one p)
    let r (p : Roots) : Pb (fst loops loops) pathEnd := ⟨(star, star), path p, rfl⟩
    let B (v : Roots) : r 1 ⟶ r p := ⟨((p, v), w), (Category.comp_id _).trans
      (Category.id_comp _).symm⟩
    let U : Pb (fst loops loops) pathEnd ⥤ SingleObj Roots := onFst a h ≫ evalSnd ε
    let A (v : Roots) : q 1 ⟶ q p := (show Pb (fst loops loops) pathEnd ⥤ Pb e pathEnd from
      onFst a h).map (B v)
    let t (p : Roots) : Roots := θ.hom.app (r p)
    let c (v : Roots) : Roots := V.map (A v)
    have n : ∀ v, t p * c v = v * t 1 := fun v => θ.hom.naturality (B v)
    have hA : A 1 ≫ (L p).asHom = (L 1).asHom ≫ A p := Subtype.ext (Prod.ext
      (ζ.naturality (X := star) (Y := star) p)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    have k : ρ p * c 1 = c p * ρ 1 :=
      (V.map_comp (A 1) (L p).asHom).symm.trans
        ((congrArg V.map hA).trans (V.map_comp (L 1).asHom (A p)))
    have e₁ : c 1 = (t p)⁻¹ * t 1 := by rw [eq_inv_mul_iff_mul_eq, n, one_mul]
    have e₂ : c p = (t p)⁻¹ * (p * t 1) := by rw [eq_inv_mul_iff_mul_eq, n]
    rw [e₁, e₂] at k
    rw [← mul_left_inj ((t p)⁻¹ * t 1), k]
    ac_rfl
  obtain ⟨p, hp⟩ := Roots.unbounded m hm
  apply hp
  have := hρ p
  rwa [key, mul_pow, hρ, mul_one] at this

end ComputationalPaths.PathCategories
