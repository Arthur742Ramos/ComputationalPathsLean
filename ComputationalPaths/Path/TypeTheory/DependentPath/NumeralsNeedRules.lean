/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Numerals

/-!
# With a universe, canonicity needs the two rules

In a calculus with numbers and a universe, suppose that the triangle rule for pairs is missing, or
that there are functions and both value rules for extensionality are missing.  Then **some closed
number has no path to a numeral** (`HasNumerals.coherent`).

The type `two` has two points, `0` and `1`, and a code.  Without one of the two rules the eta step
or the extensionality path gives a loop at this code that no rule computes.  Transport the point `0`
along the loop and take the number `t` of the result.  The groupoid model reads the loop as the
identity, and then `t` is `0`.  It can also read it as a permutation of the points, as long as each
set gets one that commutes with all bijections.  `flip` is such a choice: it exchanges the two
points of each set with two points.  Then `t` is not `0`.  A path from `t` to a numeral would give
the same value in both models.

* `Tm.along`: the number `t` for a loop.
* `value_along`: its value in a model.
* `Model.permute`: a model with other permutations.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## The other point of a set with two points -/

open Classical in
/-- The other point, if there is exactly one. -/
noncomputable def other {X : Type u} (x : X) : X :=
  if h : ∃ y, y ≠ x ∧ ∀ z, z ≠ x → z = y then h.choose else x

theorem other_eq {X : Type u} {x y : X} (h : y ≠ x) (h' : ∀ z, z ≠ x → z = y) : other x = y := by
  have k : ∃ y, y ≠ x ∧ ∀ z, z ≠ x → z = y := ⟨y, h, h'⟩
  rw [other, dif_pos k]
  exact h' _ k.choose_spec.1

theorem other_of_not {X : Type u} {x : X} (h : ¬ ∃ y, y ≠ x ∧ ∀ z, z ≠ x → z = y) :
    other x = x := dif_neg h

theorem other_other {X : Type u} (x : X) : other (other x) = x := by
  by_cases h : ∃ y, y ≠ x ∧ ∀ z, z ≠ x → z = y
  · obtain ⟨y, h, h'⟩ := h
    rw [other_eq h h']
    refine other_eq h.symm fun z hz => ?_
    exact Classical.byContradiction fun k => hz (h' z k)
  · rw [other_of_not h, other_of_not h]

theorem other_natural {X Y : Type u} (e : X ≃ Y) (x : X) : other (e x) = e (other x) := by
  by_cases h : ∃ y, y ≠ x ∧ ∀ z, z ≠ x → z = y
  · obtain ⟨y, h, h'⟩ := h
    rw [other_eq h h']
    refine other_eq (fun k => h (e.injective k)) fun z hz => ?_
    rw [← h' (e.symm z) fun k => hz (by rw [← k, e.apply_symm_apply]), e.apply_symm_apply]
  · rw [other_of_not h, other_of_not]
    rintro ⟨y, k, k'⟩
    refine h ⟨e.symm y, fun h => k (by rw [← h, e.apply_symm_apply]), fun z hz => ?_⟩
    rw [← k' (e z) fun h => hz (e.injective h), e.symm_apply_apply]

/-- Exchange the two points of a set with two points, and move nothing in other sets. -/
noncomputable def flip (X : Type u) : X ≃ X := ⟨other, other, other_other, other_other⟩

/-- The same model with other permutations of sets. -/
def Model.permute (M : Model S) (s t : ∀ X : Type u, X ≃ X)
    (hs : ∀ {X Y : Type u} (e : X ≃ Y) (x : X), s Y (e x) = e (s X x))
    (ht : ∀ {X Y : Type u} (e : X ≃ Y) (x : X), t Y (e x) = e (t X x))
    (hs' : S.Triangle → ∀ X, s X = Equiv.refl X)
    (ht' : S.ExtBeta ∨ S.ExtRefl → ∀ X, t X = Equiv.refl X) :
    Model S :=
  { M with
    setTurn := s, setTurn_natural := hs, setTurn_eq := hs'
    setBend := t, setBend_natural := ht, setBend_eq := ht' }

theorem Model.Validates.permute {M : Model S} (h : M.Validates R) {s t hs ht hs' ht'} :
    (M.permute s t hs ht hs' ht').Validates R := by
  have e : ∀ {v w} (p : BasePath G v w), (M.permute s t hs ht hs' ht').arrow p = M.arrow p := by
    intro v w p
    induction p with
    | edge e => rfl
    | refl v => rfl
    | symm p ih => exact congrArg M.B.inv ih
    | trans p q ih ih' => exact Gpd.mul_congr M.B ih ih' _ _
  intro v w p q r
  rw [e, e, h v w p q r]

/-! ## The number of a loop -/

/-- Let `u` be a point of the universe that depends on a point of `A`, with paths `k` from `u[a]`
and `k'` from `u[b]` to the code of `two`.  Move the point `0` of `two` along the path `p` from `a`
to `b`, and take the number of the result. -/
def Tm.along (u a b p k k' : Tm S) : Tm S :=
  .fst (.unpack (two S) (Tm.transport (.el (.var 0)) (u.subst (inst b)) (.code (two S)) k'
    (Tm.transport (.el u) a b p (Tm.transport (.el (.var 0)) (.code (two S)) (u.subst (inst a))
      (Tm.symm .univ (u.subst (inst a)) (.code (two S)) k) (.pack (two S) (twoZero S))))))

section Along

variable {A : Ty S} {u a b p k k' : Tm S} (hN : S.Numbers) (hU : S.Universe)
  (hA : Derivable R (ty [] A)) (hu : Derivable R (tm [A] u .univ)) (ha : Derivable R (tm [] a A))
  (hb : Derivable R (tm [] b A)) (hp : Derivable R (tm [] p (.id A a b)))
  (hk : Derivable R (tm [] k (.id .univ (u.subst (inst a)) (.code (DependentPath.two S)))))
  (hk' : Derivable R (tm [] k' (.id .univ (u.subst (inst b)) (.code (DependentPath.two S)))))

include hU in
private theorem el_var : Derivable R (ty [(.univ : Ty S)] (.el (.var 0))) :=
  have hc := Derivable.nil.cons (.univ hU .nil)
  .el hU (.var hc .zero)

include hN hU hA hu ha hb hp hk hk'

theorem Derivable.along : Derivable R (tm [] (Tm.along u a b p k k') .nat) := by
  have hT := Derivable.two (S := S) (R := R) hN .nil
  have hc := Derivable.code hU two_hasCode hT
  have hV := Derivable.univ (R := R) hU .nil
  have ka := Derivable.inst_tm .nil hu ha
  have kb := Derivable.inst_tm .nil hu hb
  have x₀ := Derivable.pack hU two_hasCode hT (.twoZero hN .nil)
  have x₁ := Derivable.transport .nil hV (el_var hU) hc ka (.symm .nil hV ka hc hk) x₀
  have x₂ := Derivable.transport .nil hA (.el hU hu) ha hb hp x₁
  have x₃ := Derivable.transport .nil hV (el_var hU) kb hc hk' x₂
  exact .twoFst hN .nil (.unpack hU two_hasCode hT x₃)

end Along

/-! ## Its value -/

section Value

variable {M : Model S} (hM : M.Validates R)

/-- The arrow from `a` to `b` that the value of `p` is. -/
private noncomputable abbrev pathOf (M : Model S) (a b p : Tm S) : Arrow M :=
  (eval M a : SemTm M).path (eval M b) (.nil M) ((eval M p : SemTm M).obj (.nil M))

include hM

/-- Transport of an element of a set along a path. -/
private theorem transport_el {A : Ty S} {u a b p x : Tm S} (hA : Derivable R (ty [] A))
    (hu : Derivable R (tm [A] u .univ)) (ha : Derivable R (tm [] a A))
    (hp : Derivable R (tm [] p (.id A a b)))
    (hx : Derivable R (tm [] x (.el (u.subst (inst a))))) :
    (eval M (Tm.transport (.el u) a b p x) : SemTm M).obj (.nil M) =
      ((eval M u : SemTm M).arr (.cons (pathOf M a b p) (Env.nil M).one)).act
        ((eval M x : SemTm M).obj (.nil M)) := by
  have sA := (hA.sound hM).2.1
  have su := (hu.sound hM).2.2
  have sa := (ha.sound hM).2.2
  have sp := (hp.sound hM).2.2
  have sx := (hx.sound hM).2.2
  have o : (SemCtx.nil M).Ob (.nil M) := rfl
  have hT : GoodTy (motiveCtx (.nil M) (eval M A) (eval M a)) (SemTy.mem (eval M u)).wk :=
    (GoodTy.mem (GoodCtx.nil.ext sA) su).wk
  have hP := hom_path .nil sa sA sp o
  obtain ⟨e, h₁, h₂⟩ := sx.ob o
  rw [eval_inst_tm] at h₁
  have h₁ : (eval M u : SemTm M).obj (SemSub.ob (cons (eval M a) (.var M)) (.nil M)) =
    .set e.set := h₁
  rw [SemSub.cons_ob sa o] at h₁
  have L := hT.lift hP (x := (eval M x : SemTm M).obj (.nil M)) ⟨e, h₁, h₂⟩
  have k := L.1.2.2.1
  rw [L.2] at k
  simp only [Tm.transport, eval, eval_wk_ty]
  exact k.symm

/-- Path induction along a path whose value is an identity. -/
private theorem J_trivial {A C : Ty S} {a b d p : Tm S} (hA : Derivable R (ty [] A))
    (ha : Derivable R (tm [] a A)) (hb : Derivable R (tm [] b A))
    (hp : Derivable R (tm [] p (.id A a b))) (hC : Derivable R (ty (pathCtx [] A a) C))
    (hd : Derivable R (tm [] d (C.subst (inst₂ a (.refl a)))))
    (e : (eval M b : SemTm M).obj (.nil M) = (eval M a : SemTm M).obj (.nil M))
    (e' : (eval M p : SemTm M).obj (.nil M) = ((eval M a : SemTm M).obj (.nil M)).one.toPt) :
    (eval M (.J C a d b p) : SemTm M).obj (.nil M) = (eval M d : SemTm M).obj (.nil M) := by
  have sC := (hC.sound hM).2.1
  have sd := (hd.sound hM).2.2
  have sa := (ha.sound hM).2.2
  have sb := (hb.sound hM).2.2
  rw [evalCtx_pathCtx] at sC
  rw [eval_inst₂] at sd
  have := J_refl .nil (hA.sound hM).2.1 sa (hp.sound hM).2.2 sC sd
    (fun {g} hg => by
      obtain rfl : g = (Env.nil M).one := hg
      rw [sb.hom_one rfl, sa.hom_one rfl, e])
    (fun {γ} hγ => by obtain rfl : γ = .nil M := hγ; exact e') (g := (Env.nil M).one) rfl
  exact congrArg Arrow.src this

private theorem symm_trivial {A : Ty S} {a b p : Tm S} (hA : Derivable R (ty [] A))
    (ha : Derivable R (tm [] a A)) (hb : Derivable R (tm [] b A))
    (hp : Derivable R (tm [] p (.id A a b)))
    (e : (eval M b : SemTm M).obj (.nil M) = (eval M a : SemTm M).obj (.nil M))
    (e' : (eval M p : SemTm M).obj (.nil M) = ((eval M a : SemTm M).obj (.nil M)).one.toPt) :
    (eval M (Tm.symm A a b p) : SemTm M).obj (.nil M) =
      ((eval M a : SemTm M).obj (.nil M)).one.toPt :=
  J_trivial hM hA ha hb hp
    (.id (.wk₂_ty .nil hA ha hA) (.endVar .nil hA ha) (.wk₂_tm .nil hA ha ha))
    (by simpa [Exp.subst] using Derivable.refl hA ha) e e'

omit hM in
private theorem act_one {X : Type u} {e : SetPt.{u}} (h : e.set = X) :
    ((Pt.set X).one : Ar M).act (.mem e) = .mem e := by
  subst h; exact congrArg Pt.mem (SetPt.act_one e)

variable {A : Ty S} {u a b p k k' : Tm S} (hN : S.Numbers) (hU : S.Universe)
  (hA : Derivable R (ty [] A)) (hu : Derivable R (tm [A] u .univ)) (ha : Derivable R (tm [] a A))
  (hb : Derivable R (tm [] b A)) (hp : Derivable R (tm [] p (.id A a b)))
  (hk : Derivable R (tm [] k (.id .univ (u.subst (inst a)) (.code (two S)))))
  (hk' : Derivable R (tm [] k' (.id .univ (u.subst (inst b)) (.code (two S)))))

/-- The set of the points of `two`, in the model. -/
noncomputable abbrev twoSet (M : Model S) : Type u :=
  copyOf.{u} ((eval M (two S) : SemTy M).Ob (.nil M))

/-- The element of this set for a point of `two`. -/
noncomputable abbrev twoElem (M : Model S) (n : Nat) : SetPt.{u} :=
  enc.{u} ((eval M (two S) : SemTy M).Ob (.nil M)) (twoPt M n)

/-- The point of `two` for an element of this set. -/
noncomputable abbrev twoDec (M : Model S) (x : SetPt.{u}) : Pt M :=
  dec ((eval M (two S) : SemTy M).Ob (.nil M)) (.dflt M (eval M (two S) : SemTy M).sk) x

include hN hU hA hu ha hb hp hk hk'

/-- **The value of the number of a loop.** -/
private theorem value_along {e : twoSet M ≃ twoSet M}
    (vk : (eval M k : SemTm M).obj (.nil M) = (Pt.set (twoSet M)).one.toPt)
    (vk' : (eval M k' : SemTm M).obj (.nil M) = (Pt.set (twoSet M)).one.toPt)
    (vp : (eval M u : SemTm M).arr (.cons (pathOf M a b p) (Env.nil M).one) = .bij (.loop e)) :
    (eval M (Tm.along u a b p k k') : SemTm M).obj (.nil M) =
      (twoDec M ((twoElem M 0).act (.loop e))).fst := by
  have hT := Derivable.two (S := S) (R := R) hN .nil
  have hc := Derivable.code hU two_hasCode hT
  have hV := Derivable.univ (R := R) hU .nil
  have ka := Derivable.inst_tm .nil hu ha
  have kb := Derivable.inst_tm .nil hu hb
  have hs := Derivable.symm .nil hV ka hc hk
  have x₀ := Derivable.pack hU two_hasCode hT (.twoZero hN .nil)
  have x₁ := Derivable.transport .nil hV (el_var hU) hc ka hs x₀
  have x₂ := Derivable.transport .nil hA (.el hU hu) ha hb hp x₁
  have hv : Derivable R (tm [(.univ : Ty S)] (.var 0) .univ) :=
    .var (Derivable.nil.cons hV) .zero
  have hz : (twoElem M 0).set = twoSet M :=
    enc_set ((eval_isSmall two_hasCode.isSmall).ob _) (eval_two_iff.2 (.inl rfl))
  have hz' : ((twoElem M 0).act (.loop e)).set = twoSet M := SetPt.act_set hz
  -- the ends of `k` have the same value
  have ea : (eval M (u.subst (inst a)) : SemTm M).obj (.nil M) = .set (twoSet M) := by
    obtain ⟨_, q, hq⟩ := (hk.sound hM).2.2.ob rfl
    have e₁ : (eval M (u.subst (inst a)) : SemTm M).obj (.nil M) = .set q.src :=
      congrArg Arrow.src hq
    have e₂ : ((eval M k : SemTm M).obj (.nil M)).toAr = .bij q := congrArg Arrow.ar hq
    rw [vk] at e₂
    rw [e₁, ← Ar.bij_inj e₂]; rfl
  have vs := symm_trivial hM hV ka hc hk ea.symm (by rw [ea]; exact vk)
  rw [ea] at vs
  have v₁ := transport_el hM hV hv hc hs x₀
  have v₂ := transport_el hM hA hu ha hp x₁
  have v₃ := transport_el hM hV hv kb hk' x₂
  have w₁ : (eval M (.pack (two S) (twoZero S)) : SemTm M).obj (.nil M) = .mem (twoElem M 0) := rfl
  have v₁ := v₁.trans (congrArg₂ Ar.act (congrArg Pt.toAr vs) w₁)
  have v₁ := v₁.trans (act_one hz)
  rw [vp, v₁] at v₂
  have v₂ : _ = Pt.mem ((twoElem M 0).act (.loop e)) := v₂
  have v₃ := v₃.trans (congrArg₂ Ar.act (congrArg Pt.toAr vk') v₂)
  have v₃ := v₃.trans (act_one hz')
  exact congrArg (fun x : Pt M => (twoDec M x.toMem).fst) v₃

omit hM hN hU hA hu ha hb hp hk hk' in
private theorem twoDec_elem (n : Nat) (h : (eval M (two S) : SemTy M).Ob (.nil M) (twoPt M n)) :
    twoDec M (twoElem M n) = twoPt M n :=
  dec_enc ((eval_isSmall two_hasCode.isSmall).ob _) h

omit hM hN hU hA hu ha hb hp hk hk' in
/-- The identity keeps the number zero. -/
private theorem dec_refl :
    (twoDec M ((twoElem M 0).act (.loop (.refl (twoSet M))))).fst = .num 0 := by
  have h : (eval M (two S) : SemTy M).Ob (.nil M) (twoPt M 0) := eval_two_iff.2 (.inl rfl)
  have hz : (twoElem M 0).set = twoSet M := enc_set ((eval_isSmall two_hasCode.isSmall).ob _) h
  have : (twoElem M 0).act (.loop (.refl (twoSet M))) = twoElem M 0 := by
    generalize twoElem M 0 = x at hz
    obtain ⟨X, x⟩ := x
    obtain rfl : X = twoSet M := hz
    exact SetPt.act_one _
  rw [this, twoDec_elem 0 h]; rfl

omit hM hN hU hA hu ha hb hp hk hk' in
/-- The exchange of the two points moves it. -/
private theorem dec_flip :
    (twoDec M ((twoElem M 0).act (.loop (flip (twoSet M))))).fst ≠ .num 0 := by
  have sm := (eval_isSmall (M := M) two_hasCode.isSmall).ob (.nil M)
  have h : (eval M (two S) : SemTy M).Ob (.nil M) (twoPt M 0) := eval_two_iff.2 (.inl rfl)
  have h' : (eval M (two S) : SemTy M).Ob (.nil M) (twoPt M 1) := eval_two_iff.2 (.inr rfl)
  have e₀ := twoDec_elem 0 h
  have e₁ := twoDec_elem 1 h'
  have hz : (twoElem M 0).set = twoSet M := enc_set sm h
  have hz' : (twoElem M 1).set = twoSet M := enc_set sm h'
  have all : ∀ x : SetPt.{u}, x.set = twoSet M → x = twoElem M 0 ∨ x = twoElem M 1 := by
    intro x hx
    rw [← enc_dec (d := .dflt M (eval M (two S) : SemTy M).sk) sm hx]
    exact (eval_two_iff.1 (dec_mem (d := .dflt M (eval M (two S) : SemTy M).sk) sm hx)).imp
      (congrArg _) (congrArg _)
  have ne : twoElem M 0 ≠ twoElem M 1 := fun k => by
    rw [k, e₁] at e₀
    cases Pt.num_inj (congrArg Pt.fst e₀)
  suffices (twoElem M 0).act (.loop (flip (twoSet M))) = twoElem M 1 by
    rw [this, e₁]; exact fun k => by cases Pt.num_inj k
  generalize twoElem M 0 = x at *
  generalize twoElem M 1 = y at *
  obtain ⟨X, x⟩ := x
  obtain ⟨Y, y⟩ := y
  obtain rfl : X = twoSet M := hz
  obtain rfl : Y = twoSet M := hz'
  refine (SetPt.act_mk _ _).trans (congrArg (SetPt.mk _) ?_)
  exact other_eq (fun k => ne (congrArg _ k.symm)) fun z hz =>
    ((all ⟨_, z⟩ rfl).resolve_left fun k => hz (SetPt.mk_inj k)) |> SetPt.mk_inj

end Value

/-- The code of `two` has the same value in every environment. -/
private theorem code_obj {M : Model S} (γ : Env M) :
    (eval M (.code (two S)) : SemTm M).obj γ = .set (twoSet M) := by
  have : (eval M (two S) : SemTy M).Ob γ = (eval M (two S) : SemTy M).Ob (.nil M) := by
    funext x; exact propext (eval_two_iff.trans eval_two_iff.symm)
  exact congrArg (fun P => Pt.set (copyOf.{u} P)) this

/-! ## The two loops -/

/-- The pair of the code of `two` with itself. -/
abbrev codePair (S : Families.{u} G) : Tm S := .pair .univ (.code (two S)) (.code (two S))

/-- The path from `fst (pair (fst s) (snd s))`, for this pair `s`, to the code: two beta
steps. -/
def pairToCode (S : Families.{u} G) : Tm S :=
  .trans .univ (.fst (Tm.eta .univ (codePair S))) (.fst (codePair S)) (.code (two S))
    (.fstBeta .univ (.fst (codePair S)) (.snd (codePair S)))
    (.fstBeta .univ (.code (two S)) (.code (two S)))

/-- The number of the loop that the eta step gives at the code of `two`. -/
def etaNumber (S : Families.{u} G) : Tm S :=
  Tm.along (.fst (.var 0)) (Tm.eta .univ (codePair S)) (codePair S)
    (.pairEta .univ .univ (codePair S)) (pairToCode S)
    (.fstBeta .univ (.code (two S)) (.code (two S)))

/-- The function with the constant value `code two`. -/
abbrev codeFn (S : Families.{u} G) : Tm S := .lam .nat .univ (.code (two S))

/-- The identity path at each value of this function. -/
abbrev codeRefl (S : Families.{u} G) : Tm S :=
  .lam .nat (.id .univ (.app (codeFn S) (.var 0)) (.app (codeFn S) (.var 0)))
    (.refl (.app (codeFn S) (.var 0)))

/-- The number of the loop that extensionality gives at the code of `two`. -/
def extNumber (S : Families.{u} G) : Tm S :=
  Tm.along (.app (.var 0) .zero) (codeFn S) (codeFn S)
    (.fnExt .nat .univ (codeFn S) (codeFn S) (codeRefl S))
    (.lamBeta (.code (two S)) .zero) (.lamBeta (.code (two S)) .zero)

section Loops

variable (hN : S.Numbers) (hU : S.Universe)
include hU

private theorem univ_typed {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) :
    Derivable R (ty (.univ :: Γ) .univ) := .univ hU (hΓ.cons (.univ hU hΓ))

private theorem fst_typed : Derivable R (tm [(.sig .univ .univ : Ty S)] (.fst (.var 0)) .univ) :=
  have h₁ := Derivable.nil.cons (.sig (.univ hU .nil) (univ_typed hU .nil))
  .fst (.univ hU h₁) (univ_typed hU h₁) (.var h₁ .zero)

include hN

private theorem code_typed {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) :
    Derivable R (tm Γ (.code (two S)) .univ) := .code hU two_hasCode (.two hN hΓ)

private theorem pair_typed : Derivable R (tm [] (codePair S) (.sig .univ .univ)) :=
  have hc := code_typed hN hU .nil
  .pair (.univ hU .nil) (univ_typed hU .nil) hc hc

private theorem eta_typed :
    Derivable R (tm [] (Tm.eta .univ (codePair S)) (.sig .univ .univ)) :=
  have hs := pair_typed (R := R) hN hU
  have hV := Derivable.univ (R := R) hU .nil
  have hB := univ_typed (R := R) hU .nil
  .pair hV hB (.fst hV hB hs) (.snd hV hB hs)

private theorem beta_typed : Derivable R (tm [] (.fstBeta .univ (.code (two S)) (.code (two S)))
    (.id .univ (.fst (codePair S)) (.code (two S)))) :=
  have hc := code_typed hN hU .nil
  .fstBeta (.univ hU .nil) (univ_typed hU .nil) hc hc

private theorem beta_typed' :
    Derivable R (tm [] (.fstBeta .univ (.fst (codePair S)) (.snd (codePair S)))
      (.id .univ (.fst (Tm.eta .univ (codePair S))) (.fst (codePair S)))) :=
  have hs := pair_typed (R := R) hN hU
  have hV := Derivable.univ (R := R) hU .nil
  have hB := univ_typed (R := R) hU .nil
  .fstBeta hV hB (.fst hV hB hs) (.snd hV hB hs)

private theorem path_typed : Derivable R (tm [] (pairToCode S)
    (.id .univ (.fst (Tm.eta .univ (codePair S))) (.code (two S)))) :=
  have hV := Derivable.univ (R := R) hU .nil
  have hB := univ_typed (R := R) hU .nil
  .trans .nil hV (.fst hV hB (eta_typed hN hU)) (.fst hV hB (pair_typed hN hU))
    (code_typed hN hU .nil) (beta_typed' hN hU) (beta_typed hN hU)

private theorem loop_typed : Derivable R (tm [] (.pairEta .univ .univ (codePair S))
    (.id (.sig .univ .univ) (Tm.eta .univ (codePair S)) (codePair S))) :=
  .pairEta (.univ hU .nil) (univ_typed hU .nil) (pair_typed hN hU)

theorem Derivable.etaNumber : Derivable R (tm [] (etaNumber S) .nat) :=
  .along hN hU (.sig (.univ hU .nil) (univ_typed hU .nil)) (fst_typed hU) (eta_typed hN hU)
    (pair_typed hN hU) (loop_typed hN hU) (path_typed hN hU) (beta_typed hN hU)

theorem etaNumber_value {M : Model S} (hM : M.Validates R) :
    (eval M (etaNumber S) : SemTm M).obj (.nil M) =
      (twoDec M ((twoElem M 0).act (.loop (M.setTurn (twoSet M))))).fst := by
  have hV := Derivable.univ (R := R) hU .nil
  have hB := univ_typed (R := R) hU .nil
  have hf := Derivable.fst hV hB (pair_typed hN hU)
  have hf' := Derivable.fst hV hB (eta_typed hN hU)
  have hc := code_typed (R := R) hN hU .nil
  refine value_along hM hN hU (.sig hV hB) (fst_typed hU) (eta_typed hN hU)
    (pair_typed hN hU) (loop_typed hN hU) (path_typed hN hU) (beta_typed hN hU) ?_ rfl rfl
  exact J_trivial hM hV hf hc (beta_typed hN hU)
    (.id (.wk₂_ty .nil hV hf hV) (.wk₂_tm .nil hV hf hf') (.endVar .nil hV hf))
    (by simpa [Exp.subst] using beta_typed' hN hU) rfl rfl

variable (hF : S.Functions)
include hF

private theorem fn_typed {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) :
    Derivable R (tm Γ (codeFn S) (.pi .nat .univ)) :=
  have hn := Derivable.nat hN hΓ
  .lam hF hn (.univ hU (hΓ.cons hn)) (code_typed hN hU (hΓ.cons hn))

private theorem app_typed {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) {n : Tm S}
    (hn : Derivable R (tm Γ n .nat)) : Derivable R (tm Γ (.app (codeFn S) n) .univ) :=
  have h := Derivable.nat hN hΓ
  .app hF h (.univ hU (hΓ.cons h)) (fn_typed hN hU hF hΓ) hn

private theorem refl_typed : Derivable R (tm [] (codeRefl S)
    (.pi .nat (.id .univ (.app (codeFn S) (.var 0)) (.app (codeFn S) (.var 0))))) :=
  have hn := Derivable.nat (R := R) hN .nil
  have h₁ := Derivable.nil.cons hn
  have ha := app_typed hN hU hF h₁ (.var h₁ .zero)
  .lam hF hn (.id (.univ hU h₁) ha ha) (.refl (.univ hU h₁) ha)

private theorem ext_typed : Derivable R (tm []
    (.fnExt .nat .univ (codeFn S) (codeFn S) (codeRefl S))
    (.id (.pi .nat .univ) (codeFn S) (codeFn S))) :=
  have hn := Derivable.nat (R := R) hN .nil
  have hf := fn_typed (R := R) hN hU hF .nil
  .fnExt hF hn (.univ hU (Derivable.nil.cons hn)) hf hf (refl_typed hN hU hF)

private theorem at_typed :
    Derivable R (tm [(.pi .nat .univ : Ty S)] (.app (.var 0) .zero) .univ) :=
  have hn := Derivable.nat (R := R) hN .nil
  have h₁ := Derivable.nil.cons (.pi hF hn (.univ hU (Derivable.nil.cons hn)))
  have h := Derivable.nat hN h₁
  .app hF h (.univ hU (h₁.cons h)) (.var h₁ .zero) (.zero hN h₁)

private theorem lamBeta_typed : Derivable R (tm [] (.lamBeta (.code (two S)) .zero)
    (.id .univ (.app (codeFn S) .zero) (.code (two S)))) :=
  have hn := Derivable.nat (R := R) hN .nil
  have h₁ := Derivable.nil.cons hn
  .lamBeta hF hn (.univ hU h₁) (code_typed hN hU h₁) (.zero hN .nil)

theorem Derivable.extNumber : Derivable R (tm [] (extNumber S) .nat) :=
  have hn := Derivable.nat (R := R) hN .nil
  have hf := fn_typed (R := R) hN hU hF .nil
  have hb := lamBeta_typed (R := R) hN hU hF
  .along hN hU (.pi hF hn (.univ hU (Derivable.nil.cons hn))) (at_typed hN hU hF) hf hf
    (ext_typed hN hU hF) hb hb

theorem extNumber_value {M : Model S} (hM : M.Validates R) :
    (eval M (extNumber S) : SemTm M).obj (.nil M) =
      (twoDec M ((twoElem M 0).act (.loop (M.setBend (twoSet M))))).fst := by
  have hn := Derivable.nat (R := R) hN .nil
  have hf := fn_typed (R := R) hN hU hF .nil
  have hb := lamBeta_typed (R := R) hN hU hF
  have h₁ := Derivable.nil.cons hn
  have v : (eval M (.lamBeta (.code (two S)) .zero) : SemTm M).obj (.nil M) =
      (Pt.set (twoSet M)).one.toPt :=
    congrArg (fun x : Pt M => x.one.toPt) (code_obj (S := S) (SemSub.ob (cons _ _) (.nil M)))
  refine value_along hM hN hU (.pi hF hn (.univ hU h₁)) (at_typed hN hU hF) hf hf
    (ext_typed hN hU hF) hb hb v v ?_
  have e : ∀ {γ : Env M} {x : Pt M}, (SemTy.nat M).Ob γ x →
      (eval M (codeFn S) : SemTm M).pathAt (eval M (codeFn S)) (eval M (codeRefl S)) γ x =
        ⟨.set (twoSet M), .set (twoSet M), .bij (.loop (M.setBend (twoSet M)))⟩ := by
    rintro γ x ⟨n, rfl⟩
    have v : ∀ γ : Env M, ((eval M (codeFn S) : SemTm M).obj γ).app (.num n) = .set (twoSet M) :=
      fun γ => (SemTm.lam_app_obj (A := .nat M) (B := .univ M) rfl
        ⟨n, rfl⟩ rfl).trans (code_obj _)
    have r : (((eval M (codeRefl S) : SemTm M).obj γ).app (.num n)).toAr =
        (Pt.set (twoSet M)).one := by
      refine (congrArg Pt.toAr (SemTm.lam_app_obj (A := .nat M) rfl ⟨n, rfl⟩ rfl)).trans ?_
      exact congrArg Pt.one (v _)
    rw [SemTm.pathAt, v, r]
    exact congrArg (fun r => (⟨_, _, r⟩ : Arrow M))
      ((Ar.bend_bij _).trans (congrArg Ar.bij
        (setGpd.one_mul (twoSet M) (.loop (M.setBend (twoSet M))) rfl)))
  have l := fnExt_one .nil (.nat .nil) .univ (hf.sound hM).2.2 (h := eval M (codeRefl S))
    (fun _ hx => by rw [e hx]; exact ⟨.loop (M.setBend (twoSet M)), rfl⟩) (γ := .nil M)
    (x := .num 0) rfl ⟨0, rfl⟩
  exact l.trans (congrArg Arrow.ar (e ⟨0, rfl⟩))

end Loops

/-! ## Canonicity needs the rules -/

/-- The number `extNumber` has a path to a numeral only if the calculus has one of the two value
rules for extensionality. -/
theorem valueRule_of_extNumber (hN : S.Numbers) (hU : S.Universe) (hF : S.Functions) {n : Nat}
    (hn : Connected R [] .nat (extNumber S) (numeral S n)) : S.ExtBeta ∨ S.ExtRefl := by
  have hM : (presentedModel S R).Validates R := presentedModel_validates
  by_contra hT
  have e := hn.numeral_value hM
  rw [extNumber_value hN hU hF hM] at e
  have e₀ := dec_refl.symm.trans e
  obtain rfl := Pt.num_inj e₀
  let M := (presentedModel S R).permute (fun X => Equiv.refl X) (fun X => flip X)
    (fun _ _ => rfl) other_natural (fun _ _ => rfl) (fun k => absurd k hT)
  have hM' : M.Validates R := hM.permute
  have e := hn.numeral_value hM'
  rw [extNumber_value hN hU hF hM'] at e
  exact dec_flip e

/-- **With numbers and a universe, canonicity needs both rules**: if every closed number has a
path to a numeral, then the calculus has the triangle rule for pairs and, if it has functions, one
of the two value rules for extensionality. -/
theorem HasNumerals.coherent (hN : S.Numbers) (hU : S.Universe) (h : HasNumerals R S) :
    S.Coherent := by
  have hM : (presentedModel S R).Validates R := presentedModel_validates
  constructor
  · by_contra hT
    obtain ⟨n, hn⟩ := h _ (.etaNumber hN hU)
    have e := hn.numeral_value hM
    rw [etaNumber_value hN hU hM] at e
    have e₀ := dec_refl.symm.trans e
    obtain rfl := Pt.num_inj e₀
    let M := (presentedModel S R).permute (fun X => flip X) (fun X => Equiv.refl X)
      other_natural (fun _ _ => rfl) (fun k => absurd k hT) (fun _ _ => rfl)
    have hM' : M.Validates R := hM.permute
    have e := hn.numeral_value hM'
    rw [etaNumber_value hN hU hM'] at e
    exact dec_flip e
  · intro hF
    obtain ⟨_, hn⟩ := h _ (.extNumber hN hU hF)
    exact valueRule_of_extNumber hN hU hF hn

end ComputationalPaths.DependentPath
