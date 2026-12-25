/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotModel
import Mathlib.Tactic.NormNum

/-!
# A model with spaces: path induction and the operations on paths

The semantic versions of `Tm.symm`, `Tm.trans`, `Tm.map`, `Tm.transport`, `Tm.map₂` and
`Tm.obsBeta` are typed.  All of them come from path induction (`Plot.sJ_ok`).

* `Plot.sMap_eq`: the value of a function that is mapped over a path.
* `Plot.unmap_ok`: what `V.unmap` connects.
-/

namespace ComputationalPaths.DependentPath

open unitInterval

universe u w

namespace Plot

variable {X : Type w} [Inhabited X] {K K' : SCtx X} {A B C Y : STy X}

/-! ## Change of context -/

/-- `f` sends families over `K` to families over `K'`. -/
structure Sends (K K' : SCtx X) (f : Env X → Env X) : Prop where
  pl : ∀ {P : Type} [TopologicalSpace P] {ρ : P → Env X}, K.Pl ρ → K'.Pl fun p => f (ρ p)

theorem Sends.tl (hA : A.Ok) : Sends (K.ext A hA) K tl := ⟨fun h => h.1⟩

theorem Fib.pull (hA : Fib K' A) {f : Env X → Env X} (hf : Sends K K' f) : Fib K (A.pull f) where
  toOk := hA.toOk.pull f
  T hρ hs ht ha := hA.T (hf.pl hρ) hs ht ha
  T_self hγ hx := hA.T_self (hf.pl hγ) hx
  glue hρ hφ h h' := hA.glue (hf.pl hρ) hφ h h'

theorem TmOk.pull {a : STm X} (ha : TmOk K' a A) {f : Env X → Env X} (hf : Sends K K' f) :
    TmOk K (fun ρ => a (f ρ)) (A.pull f) := ⟨fun h => ha.pl (hf.pl h)⟩

theorem Sends.cons {f : Env X → Env X} (hf : Sends K K' f) (hA : A.Ok) {a : STm X}
    (ha : TmOk K a (A.pull f)) : Sends K (K'.ext A hA) fun ρ => cons (a ρ) (f ρ) :=
  ⟨fun h => ⟨hf.pl h, ha.pl h⟩⟩

theorem Sends.id : Sends K K fun ρ => ρ := ⟨fun h => h⟩

variable {a a' b c d h p q s z u : STm X}

theorem endTy_ok (hA : A.Ok) (a : STm X) :
    ((A.pull tl).id (fun ρ => a (tl ρ)) fun ρ => ρ 0).Ok := (hA.pull tl).id _ _

/-- The context of a motive: an end and a path to it. -/
noncomputable def pathS (K : SCtx X) (A : STy X) (hA : A.Ok) (a : STm X) : SCtx X :=
  (K.ext A hA).ext _ (endTy_ok hA a)

theorem Sends.at₂ (hA : A.Ok) (hb : TmOk K b A) (hp : TmOk K p (A.id a b)) :
    Sends K (pathS K A hA a) (at₂ b p) :=
  Sends.cons (Sends.cons Sends.id hA hb) (endTy_ok hA a) hp

theorem Sends.tl₂ (hA : A.Ok) : Sends (pathS K A hA a) K fun ρ => Plot.tl (Plot.tl ρ) :=
  ⟨fun h => h.1.1⟩

theorem endVar_ok (hA : A.Ok) : TmOk (pathS K A hA a) (fun ρ => ρ 1) ((A.pull tl).pull tl) :=
  ⟨fun h => h.1.2⟩

theorem pathVar_ok (hA : A.Ok) : TmOk (pathS K A hA a) (fun ρ => ρ 0)
    (((A.pull tl).pull tl).id (fun ρ => a (tl (tl ρ))) fun ρ => ρ 1) := ⟨fun h => h.2⟩

/-! ## Path induction -/

theorem continuous_mul {P : Type} [TopologicalSpace P] {s t : P → I} (hs : Continuous s)
    (ht : Continuous t) : Continuous fun p => s p * t p :=
  Continuous.subtype_mk (f := fun p => (s p : ℝ) * t p) (by fun_prop) _


theorem V.upto_zero {s : ValShape} {v : V X} (h : v.1 = .path s) : v.upto 0 = (v.at 0).refl := by
  refine V.path_ext (s := s) ((V.upto_shape v 0).trans h)
    (congrArg ValShape.path (V.at_shape h 0)) fun i => ?_
  rw [V.upto_at, zero_mul]; rfl

theorem V.upto_one {s : ValShape} {v : V X} (h : v.1 = .path s) : v.upto 1 = v :=
  V.path_ext (s := s) ((V.upto_shape v 1).trans h) h fun i => by rw [V.upto_at, one_mul]

theorem sRefl_ok (hA : A.Ok) (ha : TmOk K a A) : TmOk K (sRefl a) (A.id a a) := ⟨fun hρ =>
  ⟨fun p => congrArg ValShape.path (hA.shape (ha.pl hρ) p),
    hA.comp (ha.pl hρ) (g := fun z : _ × I => z.1) (by fun_prop), fun _ => ⟨rfl, rfl⟩⟩⟩

/-- A path gives a path of environments, from the constant path at its start. -/
theorem env_path (hA : A.Ok) (hp : TmOk K p (A.id a b)) {P : Type} [TopologicalSpace P]
    {ρ : P → Env X} (hρ : K.Pl ρ) : (pathS K A hA a).Pl fun z : P × I =>
      cons ((p (ρ z.1)).upto z.2) (cons ((p (ρ z.1)).at z.2) (ρ z.1)) := by
  have h := hp.pl hρ
  refine ⟨⟨K.comp hρ (g := fun z : P × I => z.1) (by fun_prop), h.2.1⟩,
    fun z => (V.upto_shape _ _).trans (h.1 z.1), ?_, fun z => ⟨?_, ?_⟩⟩
  · have := hA.comp h.2.1 (g := fun y : (P × I) × I => (y.1.1, y.1.2 * y.2))
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_mul (continuous_snd.comp continuous_fst) continuous_snd))
    refine Eq.mp (congrArg _ (funext fun y => ?_)) this
    exact (V.upto_at _ _ _).symm
  · exact (V.upto_at _ _ _).trans ((congrArg _ (mul_zero _)).trans (h.2.2 z.1).1)
  · exact (V.upto_at _ _ _).trans (congrArg _ (mul_one _))

theorem sJ_ok (hA : A.Ok) (hp : TmOk K p (A.id a b)) (hC : Fib (pathS K A hA a) C)
    (hd : TmOk K d (C.pull (at₂ a (sRefl a)))) : TmOk K (sJ C d p) (C.pull (at₂ b p)) := by
  refine ⟨fun {P _ ρ} hρ => ?_⟩
  have h := hp.pl hρ
  have k := hC.T (s := fun _ : P => 0) (t := fun _ => 1) (a := fun x => d (ρ x))
    (env_path hA hp hρ) (by fun_prop) (by fun_prop) (by
      refine Eq.mp (congrArg (fun e => C.Pl e _) (funext fun x => ?_)) (hd.pl hρ)
      change _ = cons ((p (ρ x)).upto 0) (cons ((p (ρ x)).at 0) (ρ x))
      rw [V.upto_zero (h.1 x), (h.2.2 x).1]; rfl)
  refine Eq.mp (congrArg (fun e => C.Pl e _) (funext fun x => ?_)) k
  change cons ((p (ρ x)).upto 1) (cons ((p (ρ x)).at 1) (ρ x)) = _
  rw [V.upto_one (h.1 x), (h.2.2 x).2]; rfl

theorem sJBeta_ok (hA : A.Ok) (ha : TmOk K a A) (hC : Fib (pathS K A hA a) C)
    (hd : TmOk K d (C.pull (at₂ a (sRefl a)))) :
    TmOk K (sJBeta C a d) ((C.pull (at₂ a (sRefl a))).id (sJ C d (sRefl a)) d) := by
  refine ⟨fun {P _ ρ} hρ => ?_⟩
  have hs := Sends.at₂ hA ha (sRefl_ok hA ha)
  have hR := hs.pl hρ
  have k := hC.T (P := P × I) (ρ := fun y => at₂ a (sRefl a) (ρ y.1.1)) (s := fun z => z.2)
    (t := fun _ => 1) (a := fun z => d (ρ z.1))
    ((pathS K A hA a).comp hR (g := fun y : (P × I) × I => y.1.1) (by fun_prop)) (by fun_prop)
    (by fun_prop) (hC.comp (hd.pl hρ) (g := fun z : P × I => z.1) (by fun_prop))
  have e : ∀ x r, (sJBeta C a d (ρ x)).at r =
      C.T (fun _ => at₂ a (sRefl a) (ρ x)) r 1 (d (ρ x)) := fun x r =>
    V.at_path (hC.shape k (x, r))
  refine ⟨fun _ => rfl, ?_, fun x => ⟨e x 0, (e x 1).trans ?_⟩⟩
  · refine Eq.mp (congrArg _ (funext fun z => ?_)) k
    exact (e z.1 z.2).symm
  · exact hC.T_self ((pathS K A hA a).comp hR (g := fun _ : I => x) (by fun_prop))
      (hC.mem (hd.pl hρ) x)

theorem sTransport_ok (hA : Fib K A) (hB : Fib (K.ext A hA.toOk) B) (hp : TmOk K p (A.id a b))
    (hz : TmOk K z (B.pull fun ρ => cons (a ρ) ρ)) :
    TmOk K (sTransport B p z) (B.pull fun ρ => cons (b ρ) ρ) :=
  sJ_ok (C := B.pull tl) hA.toOk hp (hB.pull (Sends.tl _)) hz

theorem sSymm_ok (hA : Fib K A) (ha : TmOk K a A) (hp : TmOk K p (A.id a b)) :
    TmOk K (sSymm A a p) (A.id b a) :=
  sJ_ok (C := ((A.pull tl).pull tl).id _ _) hA.toOk hp
    ((hA.pull (Sends.tl₂ hA.toOk)).id (endVar_ok hA.toOk) (ha.pull (Sends.tl₂ hA.toOk)))
    (sRefl_ok hA.toOk ha)

theorem sTrans_ok (hA : Fib K A) (ha : TmOk K a A) (hp : TmOk K p (A.id a b))
    (hq : TmOk K q (A.id b c)) : TmOk K (sTrans A a p q) (A.id a c) :=
  sJ_ok (C := ((A.pull tl).pull tl).id _ _) hA.toOk hq
    ((hA.pull (Sends.tl₂ hA.toOk)).id (ha.pull (Sends.tl₂ hA.toOk)) (endVar_ok hA.toOk)) hp

theorem sMap_ok (hA : A.Ok) (hY : Fib K Y) (ha : TmOk K a A) (hp : TmOk K p (A.id a b))
    (hu : TmOk (pathS K A hA a) u ((Y.pull tl).pull tl)) :
    TmOk K (sMap Y u a p) (Y.id (fun ρ => u (at₂ a (sRefl a) ρ)) fun ρ => u (at₂ b p ρ)) := by
  have h₀ : TmOk K (fun ρ => u (at₂ a (sRefl a) ρ)) Y := hu.pull (Sends.at₂ hA ha (sRefl_ok hA ha))
  exact sJ_ok (C := ((Y.pull tl).pull tl).id _ _) hA hp
    ((hY.pull (Sends.tl₂ hA)).id (h₀.pull (Sends.tl₂ hA)) hu) (sRefl_ok hY.toOk h₀)

/-! ## The two beta steps together -/

section

variable (hA : Fib K A) (hB : Fib (K.ext A hA.toOk) B)
  (hh : TmOk ((K.ext A hA.toOk).ext B hB.toOk) h ((Y.pull tl).pull tl)) (hY : Fib K Y)
include hh hY

omit hY in
theorem sAt₂_ok (ha : TmOk K a A) (hz : TmOk K z (B.pull fun ρ => cons (a ρ) ρ)) :
    TmOk K (fun ρ => h (at₂ a z ρ)) Y :=
  hh.pull (Sends.cons (Sends.cons Sends.id hA.toOk ha) hB.toOk hz)

theorem sMap₂_ok (ha : TmOk K a A) (ha' : TmOk K a' A) (hp : TmOk K p (A.id a a'))
    (hz : TmOk K z (B.pull fun ρ => cons (a ρ) ρ))
    (hq : TmOk K q ((B.pull fun ρ => cons (a' ρ) ρ).id (sTransport B p z) c)) :
    TmOk K (sMap₂ Y B h a a' p z q)
      (Y.id (fun ρ => h (at₂ a z ρ)) fun ρ => h (at₂ a' c ρ)) := by
  have hr := sRefl_ok hA.toOk ha
  have hz₀ := sTransport_ok hA hB hr hz
  have hz₁ := sTransport_ok hA hB hp hz
  have h₀ := sAt₂_ok hA hB hh ha hz
  have h₁ := sAt₂_ok hA hB hh ha hz₀
  have k := sJBeta_ok (C := B.pull tl) hA.toOk ha (hB.pull (Sends.tl _)) hz
  have hBa := hB.pull (Sends.cons Sends.id hA.toOk ha)
  have hBa' := hB.pull (Sends.cons Sends.id hA.toOk ha')
  have o : ∀ {a z : STm X} (ha : TmOk K a A) (hBa : (B.pull fun ρ => cons (a ρ) ρ).Ok),
      TmOk (pathS K _ hBa z) (sOnSnd h a) ((Y.pull tl).pull tl) := fun ha hBa =>
    hh.pull (Sends.cons (Sends.cons (Sends.tl₂ hBa) hA.toOk (ha.pull (Sends.tl₂ hBa))) hB.toOk
      (endVar_ok hBa))
  have m₁ := sMap_ok hBa.toOk hY hz₀ k (o ha hBa.toOk)
  have m₃ := sMap_ok hBa'.toOk hY hz₁ hq (o ha' hBa'.toOk)
  have ht := Sends.tl₂ (K := K) (a := a) hA.toOk
  have m₂ := sMap_ok (u := sOnFst B h z) hA.toOk hY ha hp <| by
    refine hh.pull (Sends.cons (Sends.cons ht hA.toOk (endVar_ok hA.toOk)) hB.toOk ?_)
    exact sTransport_ok (hA.pull ht) (hB.pull ⟨fun {P _ ρ} h =>
      (⟨ht.pl (ρ := fun p => tl (ρ p)) h.1, h.2⟩ :
        (K.ext A hA.toOk).Pl fun p => lft (fun ρ => tl (tl ρ)) (ρ p))⟩) (pathVar_ok hA.toOk)
      (hz.pull ht)
  exact sTrans_ok hY h₀ (sSymm_ok hY h₁ m₁) (sTrans_ok hY h₁ m₂ m₃)

theorem sObsBeta_ok (hs : TmOk K s (A.sig B)) : TmOk K (sObsBeta Y B h s)
    (Y.id (fun ρ => h (at₂ (fun ρ => (s ρ).fst) (fun ρ => (s ρ).snd) ρ))
      fun ρ => h (at₂ (fun ρ => (s ρ).fst) (fun ρ => (s ρ).snd) ρ)) := by
  have h₁ : TmOk K (fun ρ => (s ρ).fst) A := ⟨fun h => (hs.pl h).2.1⟩
  have h₂ : TmOk K (fun ρ => (s ρ).snd) (B.pull fun ρ => cons (s ρ).fst ρ) :=
    ⟨fun h => (hs.pl h).2.2⟩
  exact sMap₂_ok hA hB hh hY h₁ h₁ (sRefl_ok hA.toOk h₁) h₂
    (sJBeta_ok (C := B.pull tl) hA.toOk h₁ (hB.pull (Sends.tl _)) h₂)

end

/-! ## Functions applied to paths -/

theorem continuous_late : Continuous late := continuous_cl.comp (by fun_prop)

theorem continuous_dip : Continuous dip := continuous_cl.comp (by fun_prop)

@[simp] theorem late_zero : late 0 = 0 := cl_zero (by rw [Set.Icc.coe_zero]; norm_num)
@[simp] theorem late_one : late 1 = 1 := cl_one (by rw [Set.Icc.coe_one]; norm_num)
@[simp] theorem dip_zero : dip 0 = 1 := cl_one (by rw [Set.Icc.coe_zero]; norm_num)
@[simp] theorem dip_one : dip 1 = 1 := cl_one (by rw [Set.Icc.coe_one]; norm_num)

theorem side_zero_one : side 0 1 = 1 / 3 := by simp [side]

theorem toward_dip {τ : I} (h : (τ : ℝ) ≤ 1 / 3) : toward 0 1 τ = dip τ := by
  have := τ.2.1
  refine congrArg cl ?_
  rw [Set.Icc.coe_one, Set.Icc.coe_zero, max_eq_left (by linarith : 3 * (τ : ℝ) - 2 ≤ _),
    min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

theorem toward_symm {τ : I} (h : 2 / 3 ≤ (τ : ℝ)) : toward 0 1 (σ τ) = dip τ := by
  have := τ.2.2
  refine congrArg cl ?_
  rw [Set.Icc.coe_one, Set.Icc.coe_zero, unitInterval.coe_symm_eq,
    max_eq_right (by linarith : 1 - 3 * (τ : ℝ) ≤ _),
    min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

theorem dip_eq_zero {τ : I} (h : 1 / 3 ≤ (τ : ℝ)) (h' : (τ : ℝ) ≤ 2 / 3) : dip τ = 0 :=
  cl_zero (max_le (by linarith) (by linarith))

/-- The value of a function that is mapped over a path. -/
theorem sMap_eq' {ρ : Env X} {s : ValShape} (h₁ : (p ρ).1 = .path s) (h₀ : (p ρ).at 0 = a ρ) :
    sMap Y u a p ρ = .path Y.sh fun τ => Y.T (fun _ => ρ) (dip τ) 1
        (u (cons ((p ρ).upto (late τ)) (cons ((p ρ).at (late τ)) ρ))) := by
  refine congrArg (V.path Y.sh) (funext fun τ => ?_)
  have h0 : u (at₂ a (sRefl a) ρ) = u (cons ((p ρ).upto 0) (cons ((p ρ).at 0) ρ)) := by
    rw [V.upto_zero h₁, h₀]; rfl
  unfold STy.idT
  rw [side_zero_one]
  split_ifs with h₁ h₂
  · rw [toward_dip h₁, show late τ = 0 from cl_zero (by linarith), ← h0]; rfl
  · rw [dip_eq_zero (by linarith) (by linarith), show late τ = 0 from cl_zero (by linarith), ← h0]
    rfl
  · have e : dip τ = late τ := congrArg cl (max_eq_right (by linarith))
    rw [toward_symm (by linarith), ← e]; rfl

theorem sMap_eq (_ : A.Ok) (hp : TmOk K p (A.id a b)) {ρ : Env X}
    (hρ : K.Pl fun _ : Unit => ρ) :
    sMap Y u a p ρ = .path Y.sh fun τ => Y.T (fun _ => ρ) (dip τ) 1
        (u (cons ((p ρ).upto (late τ)) (cons ((p ρ).at (late τ)) ρ))) :=
  have h := hp.pl hρ
  sMap_eq' (h.1 ()) (h.2.2 ()).1

/-- What `V.unmap` connects. -/
theorem unmap_ok (hY : Fib K Y) {P : Type} [TopologicalSpace P] {ρ : P → Env X} (hρ : K.Pl ρ)
    {e : P → I → V X} (he : Y.Pl (fun z : P × I => ρ z.1) fun z => e z.1 z.2) {a b p q : STm X}
    (h₀ : ∀ x, e x 0 = a (ρ x)) (h₁ : ∀ x, e x 1 = b (ρ x))
    (hp : ∀ x, p (ρ x) = .path Y.sh fun τ => Y.T (fun _ => ρ x) (dip τ) 1 (e x (late τ)))
    (hq : ∀ x, q (ρ x) = .path Y.sh (e x)) :
    ((Y.id a b).id p q).Pl ρ fun x => .unmap Y (ρ x) (e x) := by
  -- the values before they are wrapped
  let U : (P × I) × I → V X := fun y => Y.T (fun _ => ρ y.1.1) (dip y.2)
    (cl ((1 - (y.1.2 : ℝ)) + y.1.2 * dip y.2)) (e y.1.1 (cl ((1 - y.1.2) * late y.2 + y.1.2 * y.2)))
  have cd := continuous_dip
  have cl' := continuous_late
  have c₁ : Continuous fun y : (P × I) × I => cl ((1 - (y.1.2 : ℝ)) + y.1.2 * dip y.2) :=
    continuous_cl.comp (by fun_prop)
  have c₂ : Continuous fun y : (P × I) × I =>
      cl ((1 - (y.1.2 : ℝ)) * late y.2 + y.1.2 * y.2) := continuous_cl.comp (by fun_prop)
  have hU : Y.Pl (fun y : (P × I) × I => ρ y.1.1) U :=
    hY.T (ρ := fun z : ((P × I) × I) × I => ρ z.1.1.1)
      (K.comp hρ (g := fun z : ((P × I) × I) × I => z.1.1.1) (by fun_prop)) (by fun_prop) c₁
      (hY.comp he (g := fun y : (P × I) × I =>
        (y.1.1, cl ((1 - (y.1.2 : ℝ)) * late y.2 + y.1.2 * y.2))) (by fun_prop))
  have hs := hY.shape hU
  have e₁ : ∀ x r, (V.unmap Y (ρ x) (e x)).at r = .path Y.sh fun τ => U ((x, r), τ) :=
    fun x r => V.at_path rfl
  have e₂ : ∀ x r τ, ((V.unmap Y (ρ x) (e x)).at r).at τ = U ((x, r), τ) := fun x r τ => by
    rw [e₁]; exact V.at_path (hs _)
  have hT : ∀ (x : P) (s t : I), Y.T (fun _ => ρ x) s s (e x t) = e x t := fun x s t =>
    hY.T_self (K.comp hρ (g := fun _ : I => x) (by fun_prop)) (hY.mem he (x, t))
  refine ⟨fun _ => rfl, ⟨fun z => congrArg Sigma.fst (e₁ z.1 z.2), ?_, fun z => ⟨?_, ?_⟩⟩,
    fun x => ⟨?_, ?_⟩⟩
  · refine Eq.mp (congrArg _ (funext fun y => ?_)) hU
    exact (e₂ y.1.1 y.1.2 y.2).symm
  · refine (e₂ z.1 z.2 0).trans ?_
    change Y.T _ (dip 0) (cl _) (e z.1 (cl _)) = _
    rw [dip_zero, late_zero, cl_one (by simp), cl_zero (by simp), hT, h₀]
  · refine (e₂ z.1 z.2 1).trans ?_
    change Y.T _ (dip 1) (cl _) (e z.1 (cl _)) = _
    rw [dip_one, late_one, cl_one (by simp), cl_one (by simp), hT, h₁]
  · refine (e₁ x 0).trans (Eq.trans ?_ (hp x).symm)
    refine congrArg (V.path Y.sh) (funext fun τ => ?_)
    change Y.T _ (dip τ) (cl _) (e x (cl _)) = _
    rw [cl_one (by simp), cl_eq (i := late τ) (by simp)]
  · refine (e₁ x 1).trans (Eq.trans ?_ (hq x).symm)
    refine congrArg (V.path Y.sh) (funext fun τ => ?_)
    change Y.T _ (dip τ) (cl _) (e x (cl _)) = _
    rw [cl_eq (i := dip τ) (by simp), cl_eq (i := τ) (by simp), hT]

end Plot

end ComputationalPaths.DependentPath
