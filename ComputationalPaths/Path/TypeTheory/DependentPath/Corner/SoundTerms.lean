/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.EvalSubst
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.EvalUnique

/-!
# Tools for soundness: values of types and of terms

* `EvT`, `EvM`: the value of a type and of a term.
* `Ev.inst`, `Ev.inst₂`: the value after substitution of one or two terms.
* `exists_fam`, `exists_lam`: a family of types with values has a value as a family, and a term
  with a value for each argument gives a function.
* `spair_eta`: every pair is the pair of its components.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}

/-- The type `A` has the value `X`. -/
@[reducible] def EvT (I : Interp.{u, v} G) (ρ : Env.{v + 1} K) (A : Exp S .ty)
    (X : T.{v + 1} K) : Prop :=
  Ev (k := .ty) I ρ A X

/-- The term `a` has the value `x`. -/
@[reducible] def EvM (I : Interp.{u, v} G) (ρ : Env.{v + 1} K) (a : Exp S .tm)
    (x : Dv.{v + 1} K) : Prop :=
  Ev (k := .tm) I ρ a x

theorem dv_val {X : T.{u} K} (a : Sec X.fm.toPre) : X.dv (a.val id) = ⟨X, a⟩ :=
  (Dv.eq_dv ⟨X, a⟩).symm

theorem ext_id (ρ : Env.{u} K) (X : T.{u} K) (a : Sec X.fm.toPre) :
    ext ρ X id (a.val id) = cons ⟨X, a⟩ ρ := congrArg (cons · ρ) (dv_val a)

theorem EvM.cast {ρ : Env.{v + 1} K} {a : Tm S} {x y : Dv K} (h : EvM I ρ a x) (e : x = y) :
    EvM I ρ a y := e ▸ h
theorem EvT.cast {ρ : Env.{v + 1} K} {a : Exp S .ty} {x y : T K} (h : EvT I ρ a x) (e : x = y) :
    EvT I ρ a y := e ▸ h
theorem Ev.env {k : Kind} {ρ ρ' : Env.{v + 1} K} {a : Exp S k} {x : Val K k} (h : Ev I ρ a x)
    (e : ρ = ρ') :
    Ev I ρ' a x := e ▸ h

/-- A value of a given type. -/
theorem Dv.of_ty {x : Dv.{u} K} {X : T.{u} K} (h : x.ty = X) : ∃ a : Sec X.fm.toPre,
    x = ⟨X, a⟩ := by
  subst h; exact ⟨x.el, rfl⟩

theorem Ev.inst {k : Kind} {ρ : Env.{v + 1} K} {a : Tm S} {x : Dv K} {t : Exp S k} {v : Val K k}
    (ha : EvM I ρ a x) (h : Ev I (cons x ρ) t v) : Ev I ρ (t.subst (inst a)) v :=
  h.subst fun i => by cases i with | zero => exact ha | succ i => exact .var

theorem Ev.inst₂ {k : Kind} {ρ : Env.{v + 1} K} {a b : Tm S} {x y : Dv K}
    {t : Exp S k} {v : Val K k}
    (ha : EvM I ρ a x) (hb : EvM I ρ b y) (h : Ev I (cons y (cons x ρ)) t v) :
    Ev I ρ (t.subst (inst₂ a b)) v :=
  h.subst fun i => by
    rcases i with _ | _ | i
    · exact hb
    · exact ha
    · exact .var

/-! ## Families from values -/

theorem exists_fam {ρ : Env.{v + 1} K} {B : Exp S .ty} {X : T K}
    (h : ∀ {L : St} (f : L → K) (u : X.el f), ∃ Z, EvT I (ext ρ X f u) B Z) :
    ∃ Y : TFam X, ∀ {L : St} (f : L → K) (u : X.el f), EvT I (ext ρ X f u) B (Y.at' f u) := by
  choose Y hY using @h
  refine ⟨⟨fun f u => Y f u, fun g f u => ?_⟩, hY⟩
  have a := (hY f u).sub g
  rw [ext_sub] at a
  exact Ev.uniq (hY (f ∘ g) _) a

theorem rs_of {X : T.{u} K} {Y : TFam X} {x : L → K} {u : X.el x} {g : M → L} {u' : X.el (x ∘ g)}
    (h : u' = X.fm.res g u) {a : Sec (Y.at' x u).fm.toPre} {a' : Sec (Y.at' (x ∘ g) u').fm.toPre}
    (e : Dv.sub ⟨_, a⟩ g = ⟨_, a'⟩) : Y.fam.rs g h (a.val id) = a'.val id := by
  refine eq_of_heq ((Y.fam.rs_heq g h _).trans ((heq_of_eq (a.res g id)).trans ?_))
  have : HEq ((Dv.sub ⟨_, a⟩ g).el.val id) ((Dv.mk _ a').el.val id) := by rw [e]
  exact this

theorem exists_lam {ρ : Env.{v + 1} K} {b : Exp S .tm} {X : T K} {Y : TFam X}
    (h : ∀ {L : St} (f : L → K) (u : X.el f), ∃ x : Sec (Y.at' f u).fm.toPre,
      EvM I (ext ρ X f u) b ⟨_, x⟩) :
    ∃ φ : Sec (X.pi Y).fm.toPre, ∀ {L : St} (f : L → K) (u : X.el f),
      EvM I (ext ρ X f u) b ((Y.at' f u).dv ((φ.val f).1 id u)) := by
  choose c hc using @h
  refine ⟨⟨fun x => ⟨fun f u => (c (x ∘ f) u).val id, fun f g u u' k => ?_⟩, fun f x => rfl⟩,
    fun f u => (hc f u).cast (dv_val _).symm⟩
  refine rs_of k ?_
  subst k
  have a := (hc _ u).sub g
  rw [ext_sub] at a
  exact Ev.uniq a (hc _ _)

/-! ## Pairs -/

theorem Dv.val_heq {v w : Dv.{u} K} (h : v = w) : HEq (v.el.val id) (w.el.val id) := by rw [h]

theorem sfst_spair {X : T.{u} K} {Y : TFam X} (a : Sec X.fm.toPre)
    (b : Sec (Y.at' id (a.val id)).fm.toPre) : sfst (spair Y a b) = a :=
  Sec.ext (X.fm.res_id (x := id) (a.val id))

theorem spair_val {X : T.{u} K} {Y : TFam X} (a : Sec X.fm.toPre)
    (b : Sec (Y.at' id (a.val id)).fm.toPre) :
    (spair Y a b).val id = (⟨a.val id, b.val id⟩ : (X.sig Y).fm.fam id) :=
  (X.sig Y).fm.res_id (x := id) _

theorem ssnd_spair {X : T.{u} K} {Y : TFam X} (a : Sec X.fm.toPre)
    (b : Sec (Y.at' id (a.val id)).fm.toPre) : ssnd (spair Y a b) = ⟨_, b⟩ :=
  (congrArg (fun p : (X.sig Y).fm.fam id => (Y.at' id p.1).dv p.2) (spair_val a b)).trans (dv_val b)

theorem sig_ext {X : T.{u} K} {Y : TFam X} {s t : Sec (X.sig Y).fm.toPre} (h : sfst s = sfst t)
    (h' : ssnd s = ssnd t) : s = t := by
  refine Sec.ext ?_
  have h₁ : (s.val id).1 = (t.val id).1 := congrArg (fun a : Sec X.fm.toPre => a.val id) h
  refine Fam.pair_ext h₁ (eq_of_heq ((cast_heq _ _).trans ?_))
  have a := Dv.val_heq h'
  exact ((heq_of_eq ((Y.at' id _).fm.res_id (x := id) _)).symm.trans a).trans
    (heq_of_eq ((Y.at' id _).fm.res_id (x := id) _))

theorem spair_eta {X : T.{u} K} {Y : TFam X} (s : Sec (X.sig Y).fm.toPre) :
    ∃ b : Sec (Y.at' id ((sfst s).val id)).fm.toPre, ssnd s = ⟨_, b⟩ ∧ spair Y (sfst s) b = s :=
  ⟨_, rfl, sig_ext (sfst_spair _ _) (ssnd_spair _ _)⟩

/-! ## Constant paths -/

theorem extP_left (ρ : Env.{u} K) {X : T.{u} K} {a b : Sec X.fm.toPre}
    (p : Sec (X.path a b).fm.toPre) :
    (extP ρ p).sub (side false id) = cons ⟨_, kon a⟩ (cons ⟨X, a⟩ ρ) := by
  funext i
  rcases i with _ | _ | i
  · exact conn_left p
  · exact line_dv_left p
  · rfl

theorem extP_right (ρ : Env.{u} K) {X : T.{u} K} {a b : Sec X.fm.toPre}
    (p : Sec (X.path a b).fm.toPre) :
    (extP ρ p).sub (side true id) = cons ⟨_, p⟩ (cons ⟨X, b⟩ ρ) := by
  funext i
  rcases i with _ | _ | i
  · exact conn_right p
  · exact line_dv_right p
  · rfl

theorem conn_kon {X : T.{u} K} (a : Sec X.fm.toPre) :
    Dv.mk _ (conn (kon a)) = ⟨_, kon (X := X.sub pr) (a.sub pr)⟩ := by
  have h : ∀ {c : Sec (X.sub pr).fm.toPre} (q : Sec ((X.sub pr).path (a.sub pr) c).fm.toPre),
      c = a.sub pr → (q.val id).1 = a.val (pr ∘ pr) →
      Dv.mk _ q = ⟨_, kon (X := X.sub pr) (a.sub pr)⟩ := by
    intro c q h k; subst h
    exact congrArg (Dv.mk _) (Sec.ext (Subtype.ext k))
  exact h _ (line_const a) (a.res _ _)

theorem extP_kon (ρ : Env.{u} K) {X : T.{u} K} (a : Sec X.fm.toPre) :
    extP ρ (kon a) = Env.sub (cons ⟨_, kon a⟩ (cons ⟨X, a⟩ ρ)) pr := by
  funext i
  rcases i with _ | _ | i
  · exact conn_kon a
  · exact congrArg (Dv.mk (X.sub pr)) (line_const a)
  · rfl

end ComputationalPaths.DependentPath.Corner
