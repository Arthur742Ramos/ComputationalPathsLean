/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Examples
import ComputationalPaths.Path.TypeTheory.DependentPath.Leaves

/-!
# The universe

A calculus with `Universe` has a type `univ` whose points `a` have elements `el a`.  The
types that have a point in it, `code A`, are the types with `Exp.HasCode`.  With `Functions`
the universe is univalent: a function with an inverse gives a path between two points of
`univ`, and transport along this path computes to the function.

The groupoid model covers these rules, so the results of `Conservative.lean` hold with a
universe too: for instance `connected_quote_iff`, that no base paths are identified.  This
file adds the following.

* `pack_connected_iff`: the paths of `A` are the paths between the elements of its code.
* `codePath`: a path `p` from `a` to `b` gives a path from `code B[a]` to `code B[b]`, and
  transport along it is transport in `B` along `p` (`transport_codePath`).
* `codePath_refl`: if this path is connected to `refl` for a loop in the base, then the loop
  carries every given point of `B` to itself.
* `codeLoop_not_refl`: so the universe is not a set.  The double cover of the circle gives a
  loop in it that is not connected to `refl`.
* `Connected.ua_app`: a univalence path determines the values of its function.
  `Univalence.lean` proves the converse, and that every path in the universe is of this form.

The model reads the points of the universe as sets.  The calculus has no rule that says that
two paths in `el a` are connected.  This matches `rel_not_connected_refl`: the paths of the
base from `v` to `w` have a code, and there may be several paths between two of them.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Γ : Ctx S} {A B : Ty S}
  {a b f f' g g' h h' k k' p x y : Tm S}

/-- The same families, for the calculus with a universe. -/
def Families.withUniverse (S : Families.{u} G) : Families.{u} G := { S with Universe := True }

theorem Families.withUniverse_universe (S : Families.{u} G) : S.withUniverse.Universe := trivial

/-- The elements of the newest variable. -/
theorem Derivable.elVar (hU : S.Universe) (hΓ : Derivable R (ctx Γ)) :
    Derivable R (ty (.univ :: Γ) (.el (.var 0))) :=
  .el hU (.var (hΓ.cons (.univ hU hΓ)) .zero)

/-- A type with a code has the same paths as its code. -/
theorem pack_connected_iff (hU : S.Universe) (hc : A.HasCode) (hΓ : Derivable R (ctx Γ))
    (hA : Derivable R (ty Γ A)) (hx : Derivable R (tm Γ x A)) (hy : Derivable R (tm Γ y A)) :
    Connected R Γ (.el (.code A)) (.pack A x) (.pack A y) ↔ Connected R Γ A x y := by
  have hE : Derivable R (ty Γ (.el (.code A))) := .el hU (.code hU hc hA)
  have px := Derivable.pack hU hc hA hx
  have py := Derivable.pack hU hc hA hy
  constructor
  · intro h
    have hΔ := hΓ.cons hE
    have := h.map hΓ hE hA px py (f := .unpack A.wk (.var 0))
      (.unpack hU (hc.ren _) (hA.wk_ty hΔ) (.var hΔ .zero))
    simp only [Exp.subst, Exp.wk_inst, cons_zero] at this
    have ux := Derivable.unpack hU hc hA px
    have uy := Derivable.unpack hU hc hA py
    exact (Connected.sym hΓ hA ux hx ⟨_, .unpackPack hU hc hA hx⟩).tr hΓ hA hx ux hy
      (this.tr hΓ hA ux uy hy ⟨_, .unpackPack hU hc hA hy⟩)
  · intro h
    have hΔ := hΓ.cons hA
    have := h.map hΓ hA hE hx hy (f := .pack A.wk (.var 0))
      (.pack hU (hc.ren _) (hA.wk_ty hΔ) (.var hΔ .zero))
    simpa only [Exp.subst, Exp.wk_inst, cons_zero] using this

/-! ## Paths between codes -/

/-- The path from `code B[a]` to `code B[b]` that a path from `a` to `b` gives.  `B` has one
more variable. -/
def codePath (B : Ty S) (a b p : Tm S) : Tm S := Tm.map .univ (Exp.code B).wk a b p

section CodePath

variable (hU : S.Universe) (hc : B.HasCode) (hΓ : Derivable R (ctx Γ)) (hA : Derivable R (ty Γ A))
  (hB : Derivable R (ty (A :: Γ) B)) (ha : Derivable R (tm Γ a A)) (hb : Derivable R (tm Γ b A))
  (hp : Derivable R (tm Γ p (.id A a b)))
include hU hc hΓ hA hB ha hb hp

theorem Derivable.codePath : Derivable R (tm Γ (codePath B a b p)
    (.id .univ (.code (B.subst (inst a))) (.code (B.subst (inst b))))) := by
  have := Derivable.map hΓ hA (.univ hU hΓ) ha hb hp (u := (Exp.code B).wk)
    ((Derivable.code hU hc hB).wk_tm (.pathCtx hΓ hA ha))
  rwa [Exp.wk_inst₂, Exp.wk_inst₂] at this

/-- **Transport along a path of codes** is transport in the type. -/
theorem transport_codePath (hx : Derivable R (tm Γ x (B.subst (inst a)))) :
    Connected R Γ (.el (.code (B.subst (inst b))))
      (Tm.transport (.el (.var 0)) (.code (B.subst (inst a))) (.code (B.subst (inst b)))
        (DependentPath.codePath B a b p) (.pack (B.subst (inst a)) x))
      (.pack (B.subst (inst b)) (Tm.transport B a b p x)) := by
  have hV := Derivable.univ hU hΓ
  have hBa := Derivable.inst_ty hΓ hB ha
  have hca := hc.subst (inst a)
  have hC := Derivable.code hU hc hB
  have hCa := Derivable.code hU hca hBa
  have hpx := Derivable.pack hU hca hBa hx
  have hΔ := Derivable.pathCtx hΓ hA ha
  have hB' := hB.wk_ty hΔ
  have hx' := Derivable.wk₂_tm hΓ hA ha hx
  have h₀ := Derivable.refl hA ha
  have hP := Derivable.codePath hU hc hΓ hA hB ha ha h₀
  have hE := Derivable.elVar hU hΓ
  -- both sides along the path variable
  have hs := Derivable.transport hΔ (.univ hU hΔ) (.elVar hU hΔ)
    (Derivable.wk₂_tm hΓ hA ha hCa) (hC.wk_tm hΔ)
    (by
      have := Derivable.mapOver hΓ hA ha hV (u := (Exp.code B).wk) (hC.wk_tm hΔ)
      rwa [Exp.wk_inst₂] at this)
    (Derivable.wk₂_tm hΓ hA ha hpx)
  have ht := Derivable.pack hU (hc.ren _) hB' (a := Tm.transport B.wkUnder.wkUnder a.wk.wk
    (.var 1) (.var 0) x.wk.wk) (by
      have := Derivable.transport hΔ (Derivable.wk₂_ty hΓ hA ha hA) (.wkUnder₂ hΓ hA ha hB)
        (Derivable.wk₂_tm hΓ hA ha ha) (.endVar hΓ hA ha) (.pathVar hΓ hA ha) (x := x.wk.wk)
        (by rw [wkUnder_inst, wkUnder_inst]; exact hx')
      rwa [wkUnder_end] at this)
  have := Connected.ind hA ha hb hp ((Derivable.el hU hC).wk_ty hΔ) hs ht ?_
  · simp only [Derivable.transport_subst, mapOver_inst₂, Exp.subst, Exp.wk_inst₂, Exp.wk_inst,
      wkUnder_lift_inst₂, lift_zero, cons_zero, cons_succ] at this
    exact this
  · simp only [Derivable.transport_subst, mapOver_inst₂, Exp.subst, Exp.wk_inst₂, Exp.wk_inst,
      wkUnder_lift_inst₂, lift_zero, cons_zero, cons_succ]
    have hEa := Derivable.el hU hCa
    have r := Derivable.refl hV hCa
    have l : Connected R Γ (.id .univ (.code (B.subst (inst a))) (.code (B.subst (inst a))))
        (DependentPath.codePath B a a (.refl a)) (.refl (.code (B.subst (inst a)))) := by
      have := Connected.map_refl hΓ hA hV ha (u := (Exp.code B).wk) (hC.wk_tm hΔ)
      rwa [Exp.wk_inst₂] at this
    have t := Derivable.transport hΓ hV hE hCa hCa hP hpx
    have t' := Derivable.transport hΓ hV hE hCa hCa r hpx
    have tx := Derivable.transport hΓ hA hB ha ha h₀ hx
    have e₁ := Connected.transport_congr hΓ hV hE hCa hCa hP r hpx l
    have e₂ := Connected.transport_refl hΓ hV hE hCa hpx
    have e₃ := (pack_connected_iff hU hca hΓ hBa hx tx).2
      ((Connected.transport_refl hΓ hA hB ha hx).sym hΓ hBa tx hx)
    exact e₁.tr hΓ hEa t t' (.pack hU hca hBa tx)
      (e₂.tr hΓ hEa t' hpx (.pack hU hca hBa tx) e₃)

omit hb hp in
/-- If the path of codes that a loop gives is connected to `refl`, then transport along the
loop does nothing. -/
theorem transport_of_codePath_refl (hp : Derivable R (tm Γ p (.id A a a)))
    (h : Connected R Γ (.id .univ (.code (B.subst (inst a))) (.code (B.subst (inst a))))
      (DependentPath.codePath B a a p) (.refl (.code (B.subst (inst a)))))
    (hx : Derivable R (tm Γ x (B.subst (inst a)))) :
    Connected R Γ (B.subst (inst a)) (Tm.transport B a a p x) x := by
  have hV := Derivable.univ hU hΓ
  have hBa := Derivable.inst_ty hΓ hB ha
  have hca := hc.subst (inst a)
  have hCa := Derivable.code hU hca hBa
  have hEa := Derivable.el hU hCa
  have hE := Derivable.elVar hU hΓ
  have hpx := Derivable.pack hU hca hBa hx
  have r := Derivable.refl hV hCa
  have hP := Derivable.codePath hU hc hΓ hA hB ha ha hp
  have t := Derivable.transport hΓ hV hE hCa hCa hP hpx
  have t' := Derivable.transport hΓ hV hE hCa hCa r hpx
  have tx := Derivable.transport hΓ hA hB ha ha hp hx
  have ptx := Derivable.pack hU hca hBa tx
  have e₁ := transport_codePath hU hc hΓ hA hB ha ha hp hx
  have e₂ := Connected.transport_congr hΓ hV hE hCa hCa hP r hpx h
  have e₃ := Connected.transport_refl hΓ hV hE hCa hpx
  exact (pack_connected_iff hU hca hΓ hBa tx hx).1
    ((e₁.sym hΓ hEa t ptx).tr hΓ hEa ptx t hpx (e₂.tr hΓ hEa t t' hpx e₃))

end CodePath

/-- A loop of the base whose path of codes is connected to `refl` carries every given point to
itself, up to the relations. -/
theorem codePath_refl (hU : S.Universe) {F : S.Sym} {v : G.Vertex} {q : BasePath G v v}
    (h : Connected R [] (.id .univ (.code (.fam F (.vertex v))) (.code (.fam F (.vertex v))))
      (codePath (famTy F) (.vertex v) (.vertex v) (quote S q))
      (.refl (.code (.fam F (.vertex v))))) (x : S.Pt F v) :
    ∃ r : BasePath G v v, Carries r x x ∧ BaseEqR R q r :=
  have hb : Derivable R (ty ([] : Ctx S) .base) := .base .nil
  transport_connected_iff.1 (transport_of_codePath_refl hU (B := famTy F) trivial .nil hb
    (.fam F (.var (.cons .nil hb) .zero)) (.vertex v .nil) (.quote .nil q) h (.point x .nil))

/-! ## A loop in the universe -/

theorem Carries.of_withUniverse {F : S.Sym} {v w : G.Vertex} {q : BasePath G v w}
    {x : S.Pt F v} {y : S.Pt F w} (h : Carries (S := S.withUniverse) (F := F) q x y) :
    Carries (S := S) (F := F) q x y :=
  Carries.rec (S := S.withUniverse) (F := F)
    (motive := fun q x y _ => Carries (S := S) (F := F) q x y) (fun h => .edge h)
    (fun _ => .refl _) (fun _ ih => ih.symm) (fun _ _ ih ih' => ih.trans ih') h

/-- The type of the two sheets over the vertex, in the calculus with a universe. -/
abbrev sheetCode : Tm DoubleCover.withUniverse :=
  .code (.fam (S := DoubleCover.withUniverse) () (.vertex ()))

/-- The loop in the universe that the double cover gives for the loop of the circle. -/
def codeLoop : Tm DoubleCover.withUniverse :=
  codePath (famTy (S := DoubleCover.withUniverse) ()) (.vertex ()) (.vertex ())
    (quote _ circleLoop)

theorem Derivable.codeLoop :
    Derivable (.none circle) (tm [] codeLoop (.id .univ sheetCode sheetCode)) :=
  have hb : Derivable (.none circle) (ty ([] : Ctx DoubleCover.withUniverse) .base) := .base .nil
  .codePath (B := famTy (S := DoubleCover.withUniverse) ()) trivial trivial .nil hb
    (.fam _ (.var (.cons .nil hb) .zero)) (.vertex _ .nil) (.vertex _ .nil) (.quote .nil _)

/-- **The universe is not a set.**  It has a loop that is not connected to `refl`. -/
theorem codeLoop_not_refl : ¬ Connected (.none circle) [] (.id .univ sheetCode sheetCode)
    codeLoop (.refl sheetCode) := by
  intro h
  obtain ⟨r, hr, e⟩ := codePath_refl (S := DoubleCover.withUniverse) trivial h true
  have := (Carries.of_withUniverse (S := DoubleCover) hr).eq_swapSheets
  rw [swapSheets_eq, ← winding_eq (baseEqR_none.1 e)] at this
  exact absurd this (by decide)

/-! ## Univalence -/

/-- **A univalence path determines its function.**  If two functions with inverses give
connected paths in the universe, their values are connected. -/
theorem Connected.ua_app (hU : S.Universe) (hF : S.Functions) (hΓ : Derivable R (ctx Γ))
    (ha : Derivable R (tm Γ a .univ)) (hb : Derivable R (tm Γ b .univ))
    (hf : Derivable R (tm Γ f (.maps a b))) (hg : Derivable R (tm Γ g (.maps b a)))
    (hh : Derivable R (tm Γ h (.retract a f g))) (hk : Derivable R (tm Γ k (.retract b g f)))
    (hf' : Derivable R (tm Γ f' (.maps a b))) (hg' : Derivable R (tm Γ g' (.maps b a)))
    (hh' : Derivable R (tm Γ h' (.retract a f' g')))
    (hk' : Derivable R (tm Γ k' (.retract b g' f')))
    (e : Connected R Γ (.id .univ a b) (.ua a b f g h k) (.ua a b f' g' h' k'))
    (hx : Derivable R (tm Γ x (.el a))) :
    Connected R Γ (.el b) (.app f x) (.app f' x) := by
  have hV := Derivable.univ hU hΓ
  have hE := Derivable.elVar hU hΓ
  have hB := Derivable.el hU hb
  have hA := Derivable.el hU ha
  have hu := Derivable.ua hU hF ha hb hf hg hh hk
  have hu' := Derivable.ua hU hF ha hb hf' hg' hh' hk'
  have t := Derivable.transport hΓ hV hE ha hb hu hx
  have t' := Derivable.transport hΓ hV hE ha hb hu' hx
  have ap : ∀ {f}, Derivable R (tm Γ f (.maps a b)) → Derivable R (tm Γ (.app f x) (.el b)) := by
    intro f hf
    have := Derivable.app hF hA (.el hU (hb.wk_tm (hΓ.cons hA))) hf hx
    simpa only [Exp.subst, Exp.wk_inst] using this
  exact (Connected.sym hΓ hB t (ap hf) ⟨_, .uaBeta hU hF ha hb hf hg hh hk hx⟩).tr hΓ hB (ap hf) t
    (ap hf') ((Connected.transport_congr hΓ hV hE ha hb hu hu' hx e).tr hΓ hB t t' (ap hf')
      ⟨_, .uaBeta hU hF ha hb hf' hg' hh' hk' hx⟩)

end ComputationalPaths.DependentPath
