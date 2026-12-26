/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.TermAreas

/-!
# The areas of three closed paths

For each step that can be twisted there is a closed path from `refl v` to itself whose area is the
twist, or differs from it by an amount that does not depend on the twist.

* `etaSquare_ar`: for the eta step of pairs.
* `extSquare_ar`: for extensionality.
* `packLoop_ar`: for the step `packUnpack` of codes.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open BsComp (cn)
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G}
variable {H A : Type v} [Group H] [AddCommGroup A] [DistribMulAction H A]
variable {D : Dat G H A} {num : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A}
variable {ρ : Env.{v + 1} St.one}

theorem ev_core {D' : Dat G H A} (hD : @D'.ho = @D.ho) {t : Exp S .tm} (ht : t.Core True)
    {x : Dv St.one} (hx : EvM (D.J num S) ρ t x) : EvM (D'.J num S) ρ t x := by
  rcases D with ⟨ho, a₁, a₂, a₃, a₄, a₅, h₁, h₂, h₃, h₄, h₅⟩
  rcases D' with ⟨ho', b₁, b₂, b₃, b₄, b₅, k₁, k₂, k₃, k₄, k₅⟩
  cases hD
  exact Ev.changed (k := .tm) (I := Dat.J ⟨ho, a₁, a₂, a₃, a₄, a₅, h₁, h₂, h₃, h₄, h₅⟩ num S)
    (c₀ := True) (fun _ _ _ _ _ => rfl) hx ht

theorem HasAr.kon {t : Exp S .tm} {e : Sec (LT H A St.one).fm.toPre}
    (h : EvM (D.J num S) ρ t ⟨_, Corner.kon e⟩) : HasAr D num ρ t e e 0 := ⟨_, h, ar_kon e⟩

theorem HasAr.moved_ty {T : Exp S .ty} {w u u' w' c c' p : Exp S .tm}
    {e e₁ f f₁ : Sec (LT H A St.one).fm.toPre} {n : A}
    (hT : ∀ {K : St} {ρ : Env.{v + 1} K}, EvT (D.J num S) ρ T (LT H A K))
    (hw : EvM (D.J num S) ρ w ⟨LT H A St.one, e⟩) (hu : EvM (D.J num S) ρ u ⟨LT H A St.one, e₁⟩)
    (hc : HasAr D num ρ c e₁ e 0) (hc' : HasAr D num ρ c' f₁ f 0) (hp : HasAr D num ρ p e₁ f₁ n) :
    HasAr D num ρ (Tm.moved T w u u' w' c c' p) e f n := by
  have := HasAr.trans_ty hT (t := u) (w := w') hw
      (HasAr.symm_ty hT (t := w) hu hc)
    (HasAr.trans_ty hT (t := u') (w := w') hu hp hc')
  rwa [neg_zero, zero_add, add_zero] at this

theorem HasAr.moved {a b : G.Vertex} {w u u' w' c c' p : Exp S .tm}
    {e e₁ f f₁ : Sec (LT H A St.one).fm.toPre} {n : A}
    (hw : EvM (D.J num S) ρ w ⟨LT H A St.one, e⟩) (hu : EvM (D.J num S) ρ u ⟨LT H A St.one, e₁⟩)
    (hc : HasAr D num ρ c e₁ e 0) (hc' : HasAr D num ρ c' f₁ f 0) (hp : HasAr D num ρ p e₁ f₁ n) :
    HasAr D num ρ (Tm.moved (Coef.pathTy S a b) w u u' w' c c' p) e f n :=
  .moved_ty (ev_LT a b) hw hu hc hc' hp

/-- The constant loop. -/
noncomputable def ka (K : St) : Sec (LT H A K).fm.toPre := kon (X := BT H A K) (oo H A K)

theorem ev_ka {ρ : Env.{v + 1} K} (v : G.Vertex) :
    EvM (S := S) (D.J num S) ρ (.refl (.vertex v)) ⟨LT H A K, ka K⟩ := .refl .vertex

theorem line_right_dv {X : T.{u} K} {a b : Sec X.fm.toPre} (p : Sec (X.path a b).fm.toPre)
    (i : Bool) :
    (line (X := X.fm) p).sub (side i id) = if i then b else a := by
  cases i
  · exact line_left (X := X.fm) p
  · exact line_right (X := X.fm) p

/-! ## The eta step -/

/-- The first components along a path of pairs. -/
def pf {X : T.{u} K} {Y : TFam X} {s s' : Sec (X.sig Y).fm.toPre}
    (q : Sec ((X.sig Y).path s s').fm.toPre) : Sec (X.sub (pr : St.dbl K → K)).fm.toPre :=
  sfst (X := X.sub pr) (Y := Y.sub pr) (line (X := (X.sig Y).fm) q)

theorem etaSquare_ar (v : G.Vertex) {s : Sec ((LT H A St.one).sig
    ((LT H A St.one).const (BT H A St.one))).fm.toPre}
    {q : Sec (((LT H A St.one).sig ((LT H A St.one).const (BT H A St.one))).path s s).fm.toPre}
    (hq : EvM (D.J num S) ρ (Tm.obsBeta (.sig (Plot.loops S v) .base) .base (Tm.pairVars .base)
      (Plot.reflPair S v)) ⟨_, q⟩) :
    HasAr D num ρ (Plot.etaSquare S v) (ka _) (ka _) ((lp (pf q)).ar + D.aP) := by
  let X := LT H A St.one
  let Y := X.const (BT H A St.one)
  have hB : EvF (S := S) (D.J num S) ρ X .base Y := fun _ _ => .base
  have hP : EvM (D.J num S) ρ (Plot.reflPair S v) ⟨X.sig Y, spair Y (ka _) (oo H A St.one)⟩ :=
    .pair (ev_ka v) hB .vertex
  have hs : s = spair Y (ka _) (oo H A St.one) := by
    obtain ⟨q', hq'⟩ := ev_obsBeta (ev_LT v v) hB hP
    exact eq_of_heq (T.path_inj (congrArg Dv.ty (Ev.uniq (k := .tm) hq hq'))).2.1
  subst hs
  have hη := ev_eta hB hP
  have f₁ : EvM (D.J num S) ρ (.fst (Plot.reflPair S v)) ⟨X, ka _⟩ :=
    EvM.cast (.fst hP) (congrArg (Dv.mk X) (sfst_spair _ _))
  have f₂ : EvM (D.J num S) ρ (.fst (Tm.eta .base (Plot.reflPair S v))) ⟨X, ka _⟩ :=
    EvM.cast (.fst hη) (congrArg (Dv.mk X) (sfst_spair _ _))
  let q' : Sec ((X.sig Y).path (spair Y (ka _) (oo H A St.one))
      (spair Y (ka _) (oo H A St.one))).fm.toPre :=
    (Act.fst (X := X) (((D.J num S).bt (D.J num S).tP St.one).act (oo H A St.one)
      (oo H A St.one)) (BT H A St.one)).pathT q
  have hT : EvM (D.J num S) ρ (.pairEta (Plot.loops S v) .base (Plot.reflPair S v)) ⟨_, q'⟩ :=
    Ev.pairEtaT (I := D.J num S) (c := oo H A St.one) (d := oo H A St.one) hq
  have h₀ : HasAr D num ρ (Plot.etaSquareAt S v) (ka _) (ka _) ((lp (pf q)).ar + D.aP) := by
    have k : ∀ i, (pf q').sub (side i id) = ka _ := fun i => by
      refine (congrArg (fun z : Sec (X.sig Y).fm.toPre => sfst z) (line_right_dv q' i)).trans ?_
      refine Eq.trans ?_ (sfst_spair (Y := Y) (ka _) (oo H A St.one))
      cases i <;> rfl
    have := HasAr.map (a := v) (b := v) (u := .fst (.var 1)) (t := Plot.reflPair S v) hη hT
      (.fst (X := X.sub pr) (Y := Y.sub pr) (s' := line (X := (X.sig Y).fm) q') (.var (i := 1)))
          (k false) (k true)
    refine cast (congrArg _ ?_) this
    refine Eq.trans ?_ (Bs.ar_tw D.aP D.hP (lp (pf q)))
    refine congrArg Bs.ar ?_
    refine (congrArg (fun p => dn (Subtype.val (Sigma.fst p)))
        (line_val (X := (X.sig Y).fm) _)).trans ?_
    exact congrArg (fun p => Bs.tw D.aP D.hP (fun y : St.dbl I₁ => y.1.2) (fun y => y.2)
        (dn (Subtype.val (Sigma.fst p))))
      (line_val (X := (X.sig Y).fm) q).symm
  exact HasAr.moved (ev_ka v) f₁ (.kon (.fstBeta (ev_ka v))) (.kon (.fstBeta (ev_ka v)))
    (HasAr.moved f₁ f₂ (.kon (.fstBeta f₁)) (.kon (.refl f₁)) h₀)

/-! ## The step for codes -/

theorem packLoop_ar (v : G.Vertex) : HasAr D num ρ (packLoop S v) (ka _) (ka _) D.aC := by
  let X := LT H A St.one
  have hA : ∀ {K : St} {ρ : Env K}, EvT (D.J num S) ρ (Coef.pathTy S v v) (LT H A K) := ev_LT v v
  have h : ∀ {K : St}, (LT H A K).fm.toPre.IsSmall := fun {K} =>
    EvT.small (I := D.J num S) (S := S) (ρ := fun _ => ⟨T.unit K, star K⟩) hA trivial
  let x' := spack (X := X) h (ka _)
  have ha := ev_ka (D := D) (num := num) (S := S) (ρ := ρ) v
  have hx : EvM (D.J num S) ρ (.pack (Coef.pathTy S v v) (.refl (.vertex v))) ⟨_, x'⟩ := .pack h ha
  have hy : EvM (D.J num S) ρ (.unpack (Coef.pathTy S v v) (.pack (Coef.pathTy S v v)
      (.refl (.vertex v)))) ⟨X, ka _⟩ :=
    EvM.cast (.unpack h hA hx) (congrArg (Dv.mk _) (sunpack_spack h _))
  have hx₂ := Ev.pack (A := Coef.pathTy S v v) h hy
  have hz : EvM (D.J num S) ρ (.unpack (Coef.pathTy S v v) (.pack (Coef.pathTy S v v)
      (.unpack (Coef.pathTy S v v) (.pack (Coef.pathTy S v v) (.refl (.vertex v)))))) ⟨X, ka _⟩ :=
    EvM.cast (.unpack h hA hx₂) (congrArg (Dv.mk _) (sunpack_spack h _))
  have h₀ : HasAr D num ρ (Tm.unpackEta (Coef.pathTy S v v) (.pack (Coef.pathTy S v v)
      (.refl (.vertex v)))) (ka _) (ka _) D.aC := by
    have hq := Ev.packUnpackT (I := D.J num S) (a := .vertex v) (b := .vertex v)
      (c := oo H A St.one) (d := oo H A St.one) h .vertex .vertex hx
    have k : ∀ i, (sunpack (X := X.sub pr) (h.sub pr) (line (X := (T.elt (X.fm.shrink h)).fm)
        ((Act.code h (((D.J num S).bt (D.J num S).tC St.one).act (oo H A St.one)
          (oo H A St.one))).pathT (kon x')))).sub (side i id) = ka _ := fun i => by
      refine (congrArg (sunpack (X := X) h) (line_right_dv (X := T.elt (X.fm.shrink h))
          _ i)).trans ?_
      refine Eq.trans ?_ (sunpack_spack h (ka _))
      cases i <;> rfl
    have := HasAr.map (a := v) (b := v) (u := .unpack (Coef.pathTy S v v) (.var 1))
      (t := .pack (Coef.pathTy S v v) (.refl (.vertex v))) hx₂ hq
      (.unpack (X := X.sub pr) (h.sub pr) hA .var) (k false) (k true)
    refine cast (congrArg _ ?_) this
    have z : (lp ((ka (H := H) (A := A) St.one).sub pr)).ar + D.aC = D.aC := by
      rw [lp_sub, lp_thin, zero_add]
    refine Eq.trans ?_ ((Bs.ar_tw D.aC D.hC (lp ((ka (H := H) (A := A) St.one).sub pr))).trans z)
    refine congrArg Bs.ar ?_
    refine (congrArg (fun p => dn (Subtype.val ((X.fm.shrinkNames h).i (ULift.down p))))
      (line_val (X := (T.elt (X.fm.shrink h)).fm) _)).trans ?_
    refine (congrArg (fun p => dn (Subtype.val p)) ((X.fm.shrinkNames h).ij _)).trans ?_
    refine congrArg (fun p => Bs.tw D.aC D.hC (fun y : St.dbl I₁ => y.1.2) (fun y => y.2)
        (dn (Subtype.val p))) ?_
    exact congrArg (fun s : Sec X.fm.toPre => s.val pr) (sunpack_spack h (ka _))
  have hu : HasAr D num ρ (.unpackPack (Coef.pathTy S v v) (.refl (.vertex v))) (ka _) (ka _) 0 :=
    .kon (.unpackPack ha)
  have hu' := HasAr.kon (Ev.unpackPack (I := D.J num S) (A := Coef.pathTy S v v) hy)
  have := (hu.symm (a := v) (b := v) (t := .refl (.vertex v)) hy).trans (a := v) (b := v)
    (s := .refl (.vertex v)) (t := .unpack (Coef.pathTy S v v) (.pack (Coef.pathTy S v v)
      (.refl (.vertex v)))) (w := .refl (.vertex v)) ha
    (HasAr.trans (a := v) (b := v) (t := .unpack (Coef.pathTy S v v) (.pack (Coef.pathTy S v v)
      (.refl (.vertex v)))) (w := .refl (.vertex v)) hy ((hu'.symm (a := v) (b := v)
        (t := .unpack (Coef.pathTy S v v) (.pack (Coef.pathTy S v v) (.refl (.vertex v)))) hz).trans
          (a := v) (b := v) (t := .unpack (Coef.pathTy S v v) (.pack (Coef.pathTy S v v)
            (.unpack (Coef.pathTy S v v) (.pack (Coef.pathTy S v v) (.refl (.vertex v))))))
          (w := .unpack (Coef.pathTy S v v) (.pack (Coef.pathTy S v v) (.refl (.vertex v)))) hy
              h₀) hu)
  simp only [neg_zero, zero_add, add_zero] at this
  exact this

/-! ## The step for extensionality -/

/-- The constant family of points. -/
noncomputable def cO : Pts (BT H A St.one) (BT H A St.one) :=
  ⟨fun f _ => (oo H A St.one).val f, fun _ _ _ => rfl⟩

/-- The constant family of the loops at the point, written as paths between two families of points.
-/
noncomputable abbrev LF : TFam (BT H A St.one) := (cO (H := H) (A := A)).fam cO

theorem LF_at (f : L → St.one) (u) : (LF (H := H) (A := A)).at' f u = LT H A L := rfl

/-- The function that is the constant loop everywhere. -/
noncomputable def φO : Sec ((BT H A St.one).pi LF).fm.toPre where
  val := fun _ => ⟨fun {M} _ _ => ((ka M).val id : (LT H A M).el id), fun _ _ _ _ h =>
    rs_of h rfl⟩
  res := fun _ _ => rfl

/-- The constant paths from the values of `φO` to themselves. -/
noncomputable def ηO : Sec ((BT H A St.one).pi (pathFam LF (φO (H := H) (A := A))
    φO)).fm.toPre where
  val := fun _ => ⟨fun {M} _ _ => ((kon (ka M)).val id : ((LT H A M).path (ka M) (ka M)).el id),
    fun _ _ _ _ h => rs_of h rfl⟩
  res := fun _ _ => rfl

theorem extSquare_ar (v : G.Vertex) : HasAr D num ρ (Plot.extSquare S v) (ka _) (ka _) D.aF := by
  let X := BT H A St.one
  have hB : ∀ {K : St} {ρ : Env K}, EvT (D.J num S) ρ (Plot.loops S v) (LT H A K) := ev_LT v v
  have hb : EvT (S := S) (D.J num S) ρ .base X := .base
  have hf : EvM (D.J num S) ρ (Plot.reflFn S v) ⟨_, φO⟩ :=
    .lam hb fun f u => .refl .vertex
  have happ : ∀ {L : St} (f : L → St.one) (u : X.el f), EvM (D.J num S) (Corner.ext ρ X f u)
      (.app (Plot.reflFn S v).wk (.var 0)) ⟨LT H A L, ka L⟩ := fun f u =>
    EvM.cast (ev_appVar hf f u) (dv_val (ka _))
  have hη : EvM (D.J num S) ρ (Plot.reflPaths S v) ⟨_, ηO⟩ :=
    .lam hb fun f u => EvM.cast (.refl (happ f u)) (dv_val (kon (ka _))).symm
  have hp := Ev.fnExtT (I := D.J num S) (A := .base) (a := .vertex v) (b := .vertex v)
    (c := cO) (d := cO) hf hf hη
  have ha : EvM (D.J num S) ρ (Plot.reflFn S v |>.app (.vertex v)) ⟨LT H A St.one, ka _⟩ :=
    EvM.cast (.app hf .vertex) (dv_val (ka _))
  let q : Sec ((X.pi LF).path (φO (H := H) (A := A)) φO).fm.toPre :=
    (((D.J num S).bt (D.J num S).tF St.one).pi cO cO).pathT (sext (Y := LF) ηO)
  let l : Sec (LT H A I₁).fm.toPre :=
    (sapp (X := X.sub pr) (Y := TFam.sub LF pr) (line (X := (X.pi LF).fm) q) ((oo H A _).sub pr)).el
  have h₀ : HasAr D num ρ (Plot.extSquareAt S v) (ka _) (ka _) D.aF := by
    have k : ∀ i, l.sub (side i id) = ka _ := fun i => by
      refine Dv.inj (X := LT H A St.one) ((sapp_sub (X := X.sub pr) (Y := TFam.sub LF pr)
        (line (X := (X.pi LF).fm) q) ((oo H A _).sub pr) (side i id)).trans ?_)
      refine (congrArg (fun φ => sapp (X := X) (Y := LF) φ (oo H A _)) (line_right_dv q i)).trans ?_
      refine Eq.trans ?_ (dv_val (ka St.one))
      cases i <;> rfl
    have := HasAr.map (a := v) (b := v) (u := .app (.var 1) (.vertex v))
        (t := Plot.reflFn S v) hf hp
      (l := l) (.app (X := X.sub pr) (Y := TFam.sub LF pr) (φ := line (X := (X.pi LF).fm) q)
        (.var (i := 1)) .vertex) (k false) (k true)
    refine cast (congrArg _ ?_) this
    refine Eq.trans ?_ ((Bs.ar_tw D.aF D.hF Bs.pt).trans ((congrArg (· + D.aF) Bs.ar_pt).trans
      (zero_add _)))
    refine congrArg Bs.ar ?_
    rfl
  exact HasAr.moved (ev_ka v) ha (.kon (.lamBeta .vertex (.refl .vertex)))
    (.kon (.lamBeta .vertex (.refl .vertex))) h₀

end ComputationalPaths.DependentPath.Corner
