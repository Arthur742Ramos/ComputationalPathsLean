/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Forms

/-!
# The meanings of the terms

On values: pairs and components (`spair`, `sfst`, `ssnd`), application (`sapp`), the motive of a
path induction at the line of a path (`conn`), transport along a line of types (`str`), and the
path that the paths between the values of two functions give (`sext`).  They commute with change
of stage.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

/-- The first component. -/
def sfst {X : T.{u} K} {Y : TFam X} (z : Sec (X.sig Y).fm.toPre) : Sec X.fm.toPre where
  val := fun x => (z.val x).1
  res := fun f x => congrArg Sigma.fst (z.res f x)

theorem sfst_sub {X : T.{u} K} {Y : TFam X} (z : Sec (X.sig Y).fm.toPre) (f : L → K) :
    (sfst z).sub f = sfst (X := X.sub f) (Y := Y.sub f) (z.sub f) := rfl

/-- The second component. -/
def ssnd {X : T.{u} K} {Y : TFam X} (z : Sec (X.sig Y).fm.toPre) : Dv.{u} K :=
  (Y.at' id (z.val id).1).dv (z.val id).2

theorem ssnd_sub {X : T.{u} K} {Y : TFam X} (z : Sec (X.sig Y).fm.toPre) (f : L → K) :
    (ssnd z).sub f = ssnd (X := X.sub f) (Y := Y.sub f) (z.sub f) := by
  refine (Y.dv_sub (z.val id).2 f rfl).trans ?_
  have h : (X.sig Y).fm.res f (z.val id) = z.val f := z.res f id
  exact congrArg (fun p : (X.sig Y).fm.fam f => (Y.at' f p.1).dv p.2) h

/-- The pair. -/
def spair {X : T.{u} K} (Y : TFam X) (a : Sec X.fm.toPre)
    (b : Sec (Y.at' id (a.val id)).fm.toPre) : Sec (X.sig Y).fm.toPre :=
  (X.sig Y).fm.sec (f := id) (⟨a.val id, b.val id⟩ : (X.sig Y).fm.fam id)

/-- The value of a function. -/
def sapp {X : T.{u} K} {Y : TFam X} (φ : Sec (X.pi Y).fm.toPre) (a : Sec X.fm.toPre) : Dv.{u} K :=
  (Y.at' id (a.val id)).dv ((φ.val id).1 id (a.val id))

theorem sapp_at {X : T.{u} K} {Y : TFam X} (φ : Sec (X.pi Y).fm.toPre) (x : L → K) (f : M → L)
    (u : X.el (x ∘ f)) : (φ.val x).1 f u = (φ.val (x ∘ f)).1 id u := by
  rw [← φ.res f x]; rfl

theorem sapp_sub {X : T.{u} K} {Y : TFam X} (φ : Sec (X.pi Y).fm.toPre) (a : Sec X.fm.toPre)
    (f : L → K) : (sapp φ a).sub f = sapp (X := X.sub f) (Y := Y.sub f) (φ.sub f) (a.sub f) := by
  refine (Y.dv_sub _ f (a.res f id).symm).trans ?_
  refine congrArg (Y.at' f (a.val f)).dv ?_
  exact ((φ.val id).2 id f _ _ _).trans (sapp_at φ id f _)

/-- The square between the constant path and a path. -/
def cg (x : L → St.dbl K) : St.dbl L → St.dbl L := fun y => (y.1, y.2 && (x y.1).2)

theorem cg_side (x : L → K) : cg (side false x) = side false id ∘ pr :=
  funext fun _ => Prod.ext rfl (Bool.and_false _)

theorem cg_side' (x : L → K) : cg (side true x) = id :=
  funext fun _ => Prod.ext rfl (Bool.and_true _)

/-- The square between the constant path and the path `p`. -/
noncomputable def conn {X : T.{u} K} {a b : Sec X.fm.toPre} (p : Sec (X.path a b).fm.toPre) :
    Sec ((X.sub pr).path (a.sub pr) (line (X := X.fm) p)).fm.toPre where
  val := fun {L} x => ⟨X.fm.res (cg x) (p.val (pr ∘ x)).1,
    (X.fm.res_res _ _ _).trans (p.val (pr ∘ x)).2.1, X.fm.res_res _ _ _⟩
  res := fun f x => Subtype.ext <| by
    have E := congrArg Subtype.val (p.res f (pr ∘ x))
    refine (X.fm.res_res _ _ _).trans (Eq.trans ?_ (congrArg (X.fm.res (cg (x ∘ f))) E))
    exact (X.fm.res_res (up f) (cg (x ∘ f)) (p.val (pr ∘ x)).1).symm

theorem conn_sub {X : T.{u} K} {a b : Sec X.fm.toPre} (p : Sec (X.path a b).fm.toPre) (f : L → K) :
    (conn p).sub (up f) = conn (X := X.sub f) (a := a.sub f) (b := b.sub f) (p.sub f) := rfl

theorem conn_left {X : T.{u} K} {a b : Sec X.fm.toPre} (p : Sec (X.path a b).fm.toPre) :
    Dv.sub ⟨_, conn p⟩ (side false id) = ⟨X.path a a, konst a⟩ := by
  have h : ∀ {c : Sec X.fm.toPre} (q : Sec (X.path a c).fm.toPre), c = a →
      (q.val id).1 = a.val pr → Dv.mk (X.path a c) q = ⟨X.path a a, konst a⟩ := by
    intro c q h k; subst h
    exact congrArg (Dv.mk _) (Sec.ext (Subtype.ext k))
  refine h _ (line_left (X := X.fm) p) ?_
  change X.fm.res (cg (side false id)) (p.val id).1 = _
  refine (X.fm.res_congr (cg_side id).symm _).trans ?_
  refine (X.fm.res_res (side false id) pr (p.val id).1).symm.trans ?_
  exact (congrArg (X.fm.res pr) (p.val id).2.1).trans (a.res pr id)

theorem conn_right {X : T.{u} K} {a b : Sec X.fm.toPre} (p : Sec (X.path a b).fm.toPre) :
    Dv.sub ⟨_, conn p⟩ (side true id) = ⟨X.path a b, p⟩ := by
  have h : ∀ {c : Sec X.fm.toPre} (q : Sec (X.path a c).fm.toPre), c = b →
      (q.val id).1 = (p.val id).1 → Dv.mk (X.path a c) q = ⟨X.path a b, p⟩ := by
    intro c q h k; subst h
    exact congrArg (Dv.mk _) (Sec.ext (Subtype.ext k))
  refine h _ (line_right (X := X.fm) p) ?_
  change X.fm.res (cg (side true id)) (p.val id).1 = _
  exact (X.fm.res_congr (cg_side' id).symm _).trans (X.fm.res_id _)

theorem line_dv_left {X : T.{u} K} {a b : Sec X.fm.toPre} (p : Sec (X.path a b).fm.toPre) :
    Dv.sub ⟨X.sub pr, line (X := X.fm) p⟩ (side false id) = ⟨X, a⟩ :=
  congrArg (Dv.mk X) (line_left (X := X.fm) p)

theorem line_dv_right {X : T.{u} K} {a b : Sec X.fm.toPre} (p : Sec (X.path a b).fm.toPre) :
    Dv.sub ⟨X.sub pr, line (X := X.fm) p⟩ (side true id) = ⟨X, b⟩ :=
  congrArg (Dv.mk X) (line_right (X := X.fm) p)

/-- The transport of `d` along the line of types `Z`. -/
def str (Z : T.{u} (St.dbl K)) (d : Sec (Z.sub (side false id)).fm.toPre) : Dv.{u} K :=
  ⟨Z.sub (side true id), Z.fm.tr d⟩

theorem str_sub (Z : T.{u} (St.dbl K)) (d : Sec (Z.sub (side false id)).fm.toPre) (f : L → K) :
    (str Z d).sub f = str (Z.sub (up f)) (d.sub f) := rfl

/-- The path from the transport of the start of a section to its end. -/
noncomputable def strp (Z : T.{u} (St.dbl K)) (z : Sec Z.fm.toPre) : Dv.{u} K :=
  ⟨(Z.sub (side true id)).path (Z.fm.tr (z.sub (side false id))) (z.sub (side true id)),
    Z.fm.trp z⟩

theorem strp_sub (Z : T.{u} (St.dbl K)) (z : Sec Z.fm.toPre) (f : L → K) :
    (strp Z z).sub f = strp (Z.sub (up f)) (z.sub (up f)) := rfl

/-! ## Extensionality -/

/-- The paths between the values of two functions. -/
noncomputable def pathFam {X : T.{u} K} (Y : TFam X) (φ ψ : Sec (X.pi Y).fm.toPre) : TFam X where
  at' := fun x u => (Y.at' x u).path ((Y.at' x u).fm.sec (f := id) ((φ.val x).1 id u))
    ((Y.at' x u).fm.sec (f := id) ((ψ.val x).1 id u))
  nat := fun f x u => by
    have h : ∀ φ : Sec (X.pi Y).fm.toPre, (Y.at' (x ∘ f) (X.fm.res f u)).dv
        ((φ.val (x ∘ f)).1 id (X.fm.res f u)) = ((Y.at' x u).dv ((φ.val x).1 id u)).sub f :=
      fun φ => by
        refine Eq.trans ?_ (Y.dv_sub _ f rfl).symm
        exact congrArg (T.dv _) ((sapp_at φ x f _).symm.trans ((φ.val x).2 id f u _ rfl).symm)
    exact Dv.path_congr (h φ) (h ψ)

theorem pathFam_sub {X : T.{u} K} (Y : TFam X) (φ ψ : Sec (X.pi Y).fm.toPre) (f : L → K) :
    (pathFam Y φ ψ).sub f = pathFam (X := X.sub f) (Y.sub f) (φ.sub f) (ψ.sub f) := rfl

section
variable {X : T.{u} K} {Y : TFam X} {φ ψ : Sec (X.pi Y).fm.toPre}

/-- The path of the values at an element. -/
def eE (η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre) (z : L → K) (u : X.el z) :
    (Y.at' z u).fm.fam pr := ((η.val z).1 id u).1

theorem path_res_heq {A B : T.{u} L} {a b : Sec A.fm.toPre} {a' b' : Sec B.fm.toPre}
    (h : A.path a b = B.path a' b') {x : M → L} {p : (A.path a b).el x} {q : (B.path a' b').el x}
    (k : HEq p q) : HEq p.1 q.1 := by
  obtain ⟨h₁, h₂, h₃⟩ := T.path_inj h
  subst h₁; cases h₂; cases h₃; cases k; rfl

theorem eE_res (η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre) (z : L → K) (u : X.el z) (g : M → L)
    (u' : X.el (z ∘ g)) (h : u' = X.fm.res g u) :
    HEq (eE η (z ∘ g) u') ((Y.at' z u).fm.res (up g) (eE η z u)) := by
  subst h
  have a := (sapp_at η z g (X.fm.res g u)).symm.trans ((η.val z).2 id g u _ rfl).symm
  refine (heq_of_eq (congrArg Subtype.val a)).trans ?_
  exact path_res_heq (A := Y.at' (z ∘ g) (X.fm.res g u)) (B := (Y.at' z u).sub g)
    (a := (Y.at' (z ∘ g) (X.fm.res g u)).fm.sec (f := id) ((φ.val (z ∘ g)).1 id (X.fm.res g u)))
    (b := (Y.at' (z ∘ g) (X.fm.res g u)).fm.sec (f := id) ((ψ.val (z ∘ g)).1 id (X.fm.res g u)))
    (a' := ((Y.at' z u).fm.sec (f := id) ((φ.val z).1 id u)).sub g)
    (b' := ((Y.at' z u).fm.sec (f := id) ((ψ.val z).1 id u)).sub g)
    ((pathFam Y φ ψ).nat g z u) ((pathFam Y φ ψ).fam.rs_heq g rfl _)

/-- A path from paths between values. -/
noncomputable def sext (η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre) :
    Sec ((X.pi Y).path φ ψ).fm.toPre where
  val := fun {L} x => ⟨⟨fun {M} f u => (Y.at' (x ∘ pr ∘ f) u).fm.res (gr₀ f)
      (eE η (x ∘ pr ∘ f) u), fun {M N} f g u u' h => by
    refine eq_of_heq ((Y.fam.rs_heq g h _).trans ?_)
    refine (heq_of_eq ((Y.at' (x ∘ pr ∘ f) u).fm.res_res (gr₀ f) g _)).trans ?_
    subst h
    refine HEq.trans ?_ (Fm.res_heq (congrArg T.fm (Y.nat g _ u)) (gr₀ (f ∘ g))
      (eE_res η (x ∘ pr ∘ f) u g _ rfl)).symm
    exact (heq_of_eq ((Y.at' (x ∘ pr ∘ f) u).fm.res_res (up g) (gr₀ (f ∘ g)) _)).symm⟩, by
    refine Subtype.ext ?_
    funext M f u
    refine ((η.val (x ∘ f)).1 id u).2.1.trans ?_
    exact ((Y.at' (x ∘ f) u).fm.res_id _).trans (sapp_at φ x f u).symm, by
    refine Subtype.ext ?_
    funext M f u
    refine ((η.val (x ∘ f)).1 id u).2.2.trans ?_
    exact ((Y.at' (x ∘ f) u).fm.res_id _).trans (sapp_at ψ x f u).symm⟩
  res := fun f x => rfl

theorem sext_sub (η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre) (f : L → K) :
    (sext η).sub f = sext (X := X.sub f) (Y := Y.sub f) (φ := φ.sub f) (ψ := ψ.sub f)
      (η.sub f) := rfl
end

end ComputationalPaths.DependentPath.Corner
