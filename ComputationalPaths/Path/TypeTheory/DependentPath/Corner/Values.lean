/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Operations
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Univalence
import ComputationalPaths.Path.TypeTheory.DependentPath.Syntax

/-!
# Values for codes, univalence and the steps that can be twisted

* `Act`, `Tw`: a change of the paths in a type that keeps their ends, for paths in the base, in
  pairs (`Act.fst`), in functions (`Tw.pi`) and in the elements of a code (`Act.code`).
* `spack`, `sunpack`: the elements of a type and of its code.  They are inverse to each other
  (`sunpack_spack`, `spack_sunpack`).
* `sQi`: the map with an inverse that the values of four terms give, and the values of the path
  `ua` and of its computation rule.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

/-! ## Twists -/

/-- An operation on the elements of a type that depends on a coordinate, and does nothing where the
coordinate is constant. -/
structure Act (X : Fm.{u} K) where
  op : {L : St} → {x : L → K} → (L → Bool) → X.fam x → X.fam x
  res : ∀ {L M : St} (f : M → L) {x : L → K} (r : L → Bool) (a : X.fam x),
    X.res f (op r a) = op (r ∘ f) (X.res f a)
  const : ∀ {L : St} {x : L → K} (r : L → Bool) (a : X.fam x), (∀ i j, r i = r j) → op r a = a

/-- Change of stage. -/
@[reducible] def Act.sub {X : Fm.{u} K} (t : Act X) (f : L → K) : Act (X.sub f) where
  op := t.op
  res := fun g _ r a => t.res g r a
  const := t.const

/-- The twist of a path. -/
def Act.path {X : Fm.{u} K} (t : Act X) {a b : Sec X.toPre} (p : Sec (X.path a b).toPre) :
    Sec (X.path a b).toPre where
  val := fun {L} x => ⟨t.op (fun y : St.dbl L => y.2) (p.val x).1,
    (t.res _ _ _).trans ((t.const _ _ fun _ _ => rfl).trans (p.val x).2.1),
    (t.res _ _ _).trans ((t.const _ _ fun _ _ => rfl).trans (p.val x).2.2)⟩
  res := fun f x => Subtype.ext ((t.res (up f) _ _).trans
    (congrArg (t.op _) (congrArg Subtype.val (p.res f x))))

theorem Act.path_sub {X : Fm.{u} K} (t : Act X) {a b : Sec X.toPre} (p : Sec (X.path a b).toPre)
    (f : L → K) : (t.path p).sub f = (t.sub f).path (a := a.sub f) (b := b.sub f) (p.sub f) := rfl

/-- No operation. -/
@[reducible] def Act.one (X : Fm.{u} K) : Act X :=
  ⟨fun _ a => a, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The operation on the elements at a stage, along a coordinate of it. -/
def Act.on {X : Fm.{u} K} (t : Act X) (r : K → Bool) (s : Sec X.toPre) : Sec X.toPre :=
  ⟨fun x => t.op (r ∘ x) (s.val x), fun f x => (t.res f _ _).trans (congrArg _ (s.res f x))⟩

theorem Act.on_const {X : Fm.{u} K} (t : Act X) (r : K → Bool) (h : ∀ i j, r i = r j)
    (s : Sec X.toPre) : t.on r s = s :=
  Sec.ext (t.const _ _ fun _ _ => h _ _)

/-- The line of a twisted path. -/
theorem Act.line_path {X : Fm.{u} K} (t : Act X) {a b : Sec X.toPre}
    (p : Sec (X.path a b).toPre) :
    line (t.path p) = (t.sub (pr : St.dbl K → K)).on (fun y => y.2) (line p) :=
  Sec.ext (t.res _ _ _)

/-- A twist of the base: an operation that depends on two coordinates. -/
structure Tw (B : Fm.{u} K) where
  op : {L : St} → {x : L → K} → (r s : L → Bool) → B.fam x → B.fam x
  res : ∀ {L M : St} (f : M → L) {x : L → K} (r s : L → Bool) (a : B.fam x),
    B.res f (op r s a) = op (r ∘ f) (s ∘ f) (B.res f a)
  left : ∀ {L : St} {x : L → K} (r s : L → Bool) (a : B.fam x), (∀ i j, r i = r j) → op r s a = a
  right : ∀ {L : St} {x : L → K} (r s : L → Bool) (a : B.fam x), (∀ i j, s i = s j) → op r s a = a

/-- Change of stage for twists. -/
@[reducible] def Tw.sub {B : Fm.{u} K} (t : Tw B) (f : L → K) : Tw (B.sub f) :=
  ⟨t.op, fun g _ r s a => t.res g r s a, t.left, t.right⟩

/-- No twist. -/
@[reducible] def Tw.one (B : Fm.{u} K) : Tw B :=
  ⟨fun _ _ a => a, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The twist on the paths of the base. -/
def Tw.act {B : Fm.{u} K} (t : Tw B) (a b : Sec B.toPre) : Act (B.path a b) where
  op := fun {L _} r p => ⟨t.op (fun y : St.dbl L => r y.1) (fun y => y.2) p.1,
    (t.res _ _ _ _).trans ((t.right _ _ _ fun _ _ => rfl).trans p.2.1),
    (t.res _ _ _ _).trans ((t.right _ _ _ fun _ _ => rfl).trans p.2.2)⟩
  res := fun f _ _ _ => Subtype.ext (t.res (up f) _ _ _)
  const := fun _ _ h => Subtype.ext (t.left _ _ _ fun _ _ => h _ _)

theorem Tw.act_sub {B : Fm.{u} K} (t : Tw B) (a b : Sec B.toPre) (f : L → K) :
    (t.act a b).sub f = (t.sub f).act (a.sub f) (b.sub f) := rfl

/-! ## Constant families, and families of paths in the base -/

/-- The constant family. -/
@[reducible] def T.const (X Z : T.{u} K) : TFam X := ⟨fun x _ => Z.sub x, fun _ _ _ => rfl⟩

/-- The twist of a pair in its first component. -/
def Act.fst {X : T.{u} K} (t : Act X.fm) (Z : T.{u} K) : Act (X.sig (X.const Z)).fm where
  op := fun r p => ⟨t.op r p.1, p.2⟩
  res := fun f _ r p => Sigma.ext (t.res f r p.1) HEq.rfl
  const := fun r p h => Sigma.ext (t.const r p.1 h) HEq.rfl

theorem Act.fst_sub {X : T.{u} K} (t : Act X.fm) (Z : T.{u} K) (f : L → K) :
    (t.fst Z).sub f = Act.fst (X := X.sub f) (t.sub f) (Z.sub f) := rfl

/-- Two families of points of a type. -/
structure Pts (X Z : T.{u} K) where
  at' : {L : St} → (x : L → K) → X.el x → Z.el x
  nat : ∀ {L M : St} (f : M → L) (x : L → K) (u : X.el x),
    at' (x ∘ f) (X.fm.res f u) = Z.fm.res f (at' x u)

/-- Change of stage for families of points. -/
@[reducible] def Pts.sub {X Z : T.{u} K} (c : Pts X Z) (f : L → K) : Pts (X.sub f) (Z.sub f) :=
  ⟨fun x u => c.at' (f ∘ x) u, fun g x u => c.nat g (f ∘ x) u⟩

/-- The family of paths between them. -/
noncomputable def Pts.fam {X Z : T.{u} K} (c d : Pts X Z) : TFam X where
  at' := fun x u => (Z.sub x).path (Z.fm.sec (f := x) (c.at' x u)) (Z.fm.sec (f := x) (d.at' x u))
  nat := fun f x u => by
    have h : ∀ c : Pts X Z, Z.fm.sec (f := x ∘ f) (c.at' (x ∘ f) (X.fm.res f u)) =
        (Z.fm.sec (f := x) (c.at' x u)).sub f := fun c => by
      rw [c.nat]; exact Z.fm.sec_sub _ f
    rw [h c, h d]; rfl

theorem Pts.fam_sub {X Z : T.{u} K} (c d : Pts X Z) (f : L → K) :
    (c.fam d).sub f = (c.sub f).fam (d.sub f) := rfl

theorem T.path_el {X : T.{u} K} {a a' b b' : Sec X.fm.toPre} (h : a = a') (h' : b = b') {x : L → K}
    {p : (X.path a b).el x} {q : (X.path a' b').el x} (k : p.1 = q.1) : HEq p q := by
  subst h; subst h'; exact heq_of_eq (Subtype.ext k)

theorem Pts.fam_rs {X Z : T.{u} K} (c d : Pts X Z) (x : L → K) (u : X.el x) (g : M → L)
    (p : ((c.fam d).at' x u).el id) : ((c.fam d).fam.rs g rfl p).1 = Z.fm.res (up g) p.1 :=
  eq_of_heq (path_res_heq (A := Z.sub (x ∘ g)) (B := Z.sub (x ∘ g))
    (a := Z.fm.sec (f := x ∘ g) (c.at' (x ∘ g) (X.fm.res g u)))
    (b := Z.fm.sec (f := x ∘ g) (d.at' (x ∘ g) (X.fm.res g u)))
    (a' := (Z.fm.sec (f := x) (c.at' x u)).sub g) (b' := (Z.fm.sec (f := x) (d.at' x u)).sub g)
    ((c.fam d).nat g x u) ((c.fam d).fam.rs_heq g rfl p))

/-- The path that a function to paths has at an element. -/
theorem Pts.app_nat {X Z : T.{u} K} {c d : Pts X Z} (η : Sec (X.pi (c.fam d)).fm.toPre) (x : L → K)
    (u : X.el x) (g : M → L) : Z.fm.res (up g) ((η.val x).1 id u).1 =
      ((η.val (x ∘ g)).1 id (X.fm.res g u)).1 :=
  (c.fam_rs d x u g _).symm.trans (congrArg Subtype.val
    (((η.val x).2 id g u _ rfl).trans (sapp_at η x g (X.fm.res g u))))

/-- The twist of a function at every element. -/
def Tw.pi {X Z : T.{u} K} (t : Tw Z.fm) (c d : Pts X Z) : Act (X.pi (c.fam d)).fm where
  op := fun {L x} r φ => ⟨fun {M} f u =>
      ((t.sub (x ∘ f)).act (Z.fm.sec (f := x ∘ f) (c.at' (x ∘ f) u))
        (Z.fm.sec (f := x ∘ f) (d.at' (x ∘ f) u))).op (r ∘ f) (φ.1 f u), fun {M N} f g u u' h => by
    refine Eq.trans ?_ (congrArg (((t.sub (x ∘ f ∘ g)).act
      (Z.fm.sec (f := x ∘ f ∘ g) (c.at' (x ∘ f ∘ g) u'))
        (Z.fm.sec (f := x ∘ f ∘ g) (d.at' (x ∘ f ∘ g) u'))).op (r ∘ f ∘ g)) (φ.2 f g u u' h))
    subst h
    have h : ∀ c : Pts X Z, (Z.fm.sec (f := x ∘ f) (c.at' (x ∘ f) u)).sub g =
        Z.fm.sec (f := x ∘ f ∘ g) (c.at' (x ∘ f ∘ g) (X.fm.res g u)) := fun c =>
      (Z.fm.sec_sub (f := x ∘ f) _ g).symm.trans
        (congrArg (Z.fm.sec (f := x ∘ f ∘ g)) (c.nat g (x ∘ f) u).symm)
    have k : ∀ p : ((c.fam d).at' (x ∘ f) u).el id,
        ((c.fam d).fam.rs g rfl p).1 = Z.fm.res (up g) p.1 := fun p => c.fam_rs d (x ∘ f) u g p
    refine Subtype.ext ((k _).trans ?_)
    refine (t.res (up g) _ _ _).trans ?_
    exact congrArg (t.op _ _) (k _).symm⟩
  res := fun f x r φ => rfl
  const := fun {L x} r φ h => Subtype.ext <| by
    funext M f u
    exact Act.const ((t.sub (x ∘ f)).act (Z.fm.sec (f := x ∘ f) (c.at' (x ∘ f) u))
      (Z.fm.sec (f := x ∘ f) (d.at' (x ∘ f) u))) (r ∘ f) (φ.1 f u) fun _ _ => h _ _

theorem Tw.pi_sub {X Z : T.{u} K} (t : Tw Z.fm) (c d : Pts X Z) (f : L → K) :
    (t.pi c d).sub f = Tw.pi (X := X.sub f) (Z := Z.sub f) (t.sub f) (c.sub f) (d.sub f) := rfl

/-! ## Codes -/

/-- The universe. -/
noncomputable def T.univ (K : St) : T.{u + 1} K := T.atom (Fm.univ.{u} K)

/-- The elements of a code. -/
def T.elt (A : Fm.{u} K) : T.{u + 1} K := T.atom A.ulift

theorem T.elt_sub (A : Fm.{u} K) (f : L → K) : (T.elt A).sub f = T.elt (A.sub f) := rfl

/-- The section of a code. -/
noncomputable def scode (A : Fm.{u} K) : Sec (T.univ.{u} K).fm.toPre :=
  ⟨fun x => A.sub x, fun _ _ => rfl⟩

theorem scode_val (a : Sec (T.univ.{u} K).fm.toPre) : scode (a.val id) = a := Sec.ext rfl

section
variable {X : T.{u + 1} K} (h : X.fm.toPre.IsSmall)

/-- The element of the code. -/
noncomputable def spack (a : Sec X.fm.toPre) : Sec (T.elt (X.fm.shrink h)).fm.toPre where
  val := fun x => ⟨(X.fm.shrinkNames h).j (a.val x)⟩
  res := fun f x => congrArg (fun a => ULift.up ((X.fm.shrinkNames h).j a))
    ((congrArg (X.fm.res f) ((X.fm.shrinkNames h).ij _)).trans (a.res f x))

/-- The element for an element of the code. -/
noncomputable def sunpack (a : Sec (T.elt (X.fm.shrink h)).fm.toPre) : Sec X.fm.toPre where
  val := fun x => (X.fm.shrinkNames h).i (a.val x).down
  res := fun f x => ((X.fm.shrinkNames h).ij _).symm.trans
    (congrArg (fun a => (X.fm.shrinkNames h).i a.down) (a.res f x))

theorem sunpack_spack (a : Sec X.fm.toPre) : sunpack h (spack h a) = a :=
  Sec.ext ((X.fm.shrinkNames h).ij _)
theorem spack_sunpack (a : Sec (T.elt (X.fm.shrink h)).fm.toPre) : spack h (sunpack h a) = a :=
  Sec.ext (congrArg ULift.up ((X.fm.shrinkNames h).ji _))

/-- The twist of the elements of a code. -/
noncomputable def Act.code (t : Act X.fm) : Act (T.elt (X.fm.shrink h)).fm where
  op := fun r a => ⟨(X.fm.shrinkNames h).j (t.op r ((X.fm.shrinkNames h).i a.down))⟩
  res := fun f x r a => congrArg (fun a => ULift.up ((X.fm.shrinkNames h).j a)) <| by
    refine (congrArg (X.fm.res f) ((X.fm.shrinkNames h).ij _)).trans ((t.res f r _).trans ?_)
    exact congrArg (t.op (r ∘ f)) ((X.fm.shrinkNames h).ij _).symm
  const := fun r a k => congrArg ULift.up
    ((congrArg (X.fm.shrinkNames h).j (t.const r _ k)).trans ((X.fm.shrinkNames h).ji _))
end

/-! ## Maps with an inverse, from terms -/

section
variable {A B : Fm.{u} K}

/-- The values of a function between the elements of two codes. -/
def sfn (φ : Sec ((T.elt A).pi ((T.elt A).const (T.elt B))).fm.toPre) {x : L → K} (a : A.fam x) :
    B.fam x := ((φ.val x).1 id ⟨a⟩ : ULift (B.fam x)).down

theorem sfn_nat (φ : Sec ((T.elt A).pi ((T.elt A).const (T.elt B))).fm.toPre) (f : M → L)
    {x : L → K} (a : A.fam x) : B.res f (sfn φ a) = sfn φ (A.res f a) :=
  congrArg ULift.down (((φ.val x).2 id f ⟨a⟩ ⟨A.res f a⟩ rfl).trans
    (sapp_at φ x f ⟨A.res f a⟩))

/-- The points `γ (φ x)`. -/
def sround (φ : Sec ((T.elt A).pi ((T.elt A).const (T.elt B))).fm.toPre)
    (γ : Sec ((T.elt B).pi ((T.elt B).const (T.elt A))).fm.toPre) : Pts (T.elt A) (T.elt A) :=
  ⟨fun _ a => ⟨sfn γ (sfn φ a.down)⟩, fun f _ a => congrArg ULift.up
    ((congrArg (sfn γ) (sfn_nat φ f a.down).symm).trans (sfn_nat γ f _).symm)⟩

/-- The points themselves. -/
def T.idp (X : T.{u} K) : Pts X X := ⟨fun _ a => a, fun _ _ _ => rfl⟩

/-- **The map with an inverse** that the values of terms give. -/
noncomputable def sQi (φ : Sec ((T.elt A).pi ((T.elt A).const (T.elt B))).fm.toPre)
    (γ : Sec ((T.elt B).pi ((T.elt B).const (T.elt A))).fm.toPre)
    (η : Sec ((T.elt A).pi ((sround φ γ).fam (T.idp _))).fm.toPre)
    (κ : Sec ((T.elt B).pi ((sround γ φ).fam (T.idp _))).fm.toPre) : Qi.{u} K where
  A := A
  B := B
  f := sfn φ
  g := sfn γ
  h := fun {_ x} a => (((η.val x).1 id ⟨a⟩).1 : ULift (A.fam (x ∘ pr))).down
  k := fun {_ x} a => (((κ.val x).1 id ⟨a⟩).1 : ULift (B.fam (x ∘ pr))).down
  f_nat := fun n _ a => sfn_nat φ n a
  g_nat := fun n _ a => sfn_nat γ n a
  h_nat := fun n x a => congrArg ULift.down (Pts.app_nat η x ⟨a⟩ n)
  k_nat := fun n x a => congrArg ULift.down (Pts.app_nat κ x ⟨a⟩ n)
  h0 := fun {_ x} a => (congrArg ULift.down ((η.val x).1 id ⟨a⟩).2.1).trans (A.res_id _)
  h1 := fun {_ x} a => (congrArg ULift.down ((η.val x).1 id ⟨a⟩).2.2).trans (A.res_id _)
  k0 := fun {_ x} a => (congrArg ULift.down ((κ.val x).1 id ⟨a⟩).2.1).trans (B.res_id _)
  k1 := fun {_ x} a => (congrArg ULift.down ((κ.val x).1 id ⟨a⟩).2.2).trans (B.res_id _)

theorem sQi_sub (φ : Sec ((T.elt A).pi ((T.elt A).const (T.elt B))).fm.toPre) (γ) (η) (κ)
    (f : L → K) : (sQi φ γ η κ).sub f =
      sQi (A := A.sub f) (B := B.sub f) (φ.sub f) (γ.sub f) (η.sub f) (κ.sub f) := rfl
end

/-- The path in the universe. -/
noncomputable def Qi.uaS (D : Qi.{u} K) :
    Sec ((T.univ K).path (scode D.A) (scode D.B)).fm.toPre :=
  ofLine (X := (T.univ K).fm) (scode D.ua)
    (Sec.ext D.ua_left) (Sec.ext D.ua_right)

theorem Qi.uaS_sub (D : Qi.{u} K) (f : L → K) : Dv.sub ⟨_, D.uaS⟩ f = ⟨_, (D.sub f).uaS⟩ := by
  refine congrArg (Dv.mk ((T.univ L).path (scode (D.sub f).A) (scode (D.sub f).B)))
    (Sec.ext (Subtype.ext ?_))
  exact D.ua_sub f

/-- The section over the line from an element to its value. -/
noncomputable def Qi.uaZ (D : Qi.{u} K) (a : Sec (T.elt D.A).fm.toPre) :
    Sec (T.elt D.ua).fm.toPre :=
  let z := D.uaE ⟨fun x => (a.val x).down, fun f x => congrArg ULift.down (a.res f x)⟩
  ⟨fun x => ⟨z.val x⟩, fun f x => congrArg ULift.up (z.res f x)⟩

theorem up_heq {α β : Type u} {a : α} {b : β} (h : HEq a b) :
    HEq (ULift.up.{w} a) (ULift.up.{w} b) := by cases h; rfl

theorem Dv.ext' {v w : Dv.{u} K} (h : v.ty = w.ty) (k : HEq (v.el.val id) (w.el.val id)) : v = w :=
  v.eq_dv.trans ((T.dv_congr h k).trans w.eq_dv.symm)

theorem Qi.uaZ_left (D : Qi.{u} K) (a : Sec (T.elt D.A).fm.toPre) :
    Dv.sub ⟨_, D.uaZ a⟩ (side false id) = ⟨T.elt D.A, a⟩ :=
  Dv.ext' (congrArg T.elt D.ua_left) (up_heq (D.uaE_side _ false))

theorem Qi.uaZ_right (D : Qi.{u} K) (a : Sec (T.elt D.A).fm.toPre) :
    Dv.sub ⟨_, D.uaZ a⟩ (side true id) = (T.elt D.B).dv ⟨D.f (a.val id).down⟩ :=
  Dv.ext' (congrArg T.elt D.ua_right) ((up_heq (D.uaE_side _ true)).trans
    (heq_of_eq ((T.elt D.B).fm.res_id (x := id) _).symm))

theorem Qi.uaZ_sub (D : Qi.{u} K) (a : Sec (T.elt D.A).fm.toPre) (f : L → K) :
    Dv.sub ⟨_, D.uaZ a⟩ (up f) = ⟨T.elt (D.sub f).ua, (D.sub f).uaZ (a.sub f)⟩ :=
  Dv.ext' (congrArg T.elt (D.ua_sub f)) HEq.rfl

theorem strp_congr {Z Z' : T.{u} (St.dbl K)} {z : Sec Z.fm.toPre} {z' : Sec Z'.fm.toPre}
    (h : Dv.mk Z z = ⟨Z', z'⟩) : strp Z z = strp Z' z' := by cases h; rfl

theorem str_congr {Z Z' : T.{u} (St.dbl K)} (h : Z = Z') {d : Sec (Z.sub (side false id)).fm.toPre}
    {d' : Sec (Z'.sub (side false id)).fm.toPre} (k : Dv.mk _ d = ⟨_, d'⟩) : str Z d =
    str Z' d' := by
  subst h; rw [Dv.inj k]

theorem Dv.of_ty {x : Dv.{u} K} {X : T.{u} K} (h : x.ty = X) : ∃ a : Sec X.fm.toPre,
    x = ⟨X, a⟩ := by
  subst h; exact ⟨x.el, rfl⟩

theorem Dv.val_heq {v w : Dv.{u} K} (h : v = w) : HEq (v.el.val id) (w.el.val id) := by rw [h]

theorem rs_of {X : T.{u} K} {Y : TFam X} {x : L → K} {u : X.el x} {g : M → L} {u' : X.el (x ∘ g)}
    (h : u' = X.fm.res g u) {a : Sec (Y.at' x u).fm.toPre} {a' : Sec (Y.at' (x ∘ g) u').fm.toPre}
    (e : Dv.sub ⟨_, a⟩ g = ⟨_, a'⟩) : Y.fam.rs g h (a.val id) = a'.val id := by
  refine eq_of_heq ((Y.fam.rs_heq g h _).trans ((heq_of_eq (a.res g id)).trans ?_))
  have : HEq ((Dv.sub ⟨_, a⟩ g).el.val id) ((Dv.mk _ a').el.val id) := by rw [e]
  exact this

/-- The constant path. -/
noncomputable def kon {X : T.{u} K} (a : Sec X.fm.toPre) : Sec (X.path a a).fm.toPre := konst a

/-- The path from the computed value of `Tm.map` to the value itself. -/
noncomputable def unm {W : T.{u} K} {a b : Sec W.fm.toPre} (w : Sec (W.path a b).fm.toPre) :
    Dv.{u} K := strp ((W.sub pr).path (a.sub pr) (line (X := W.fm) w)) (conn w)

theorem unm_sub {W : T.{u} K} {a b : Sec W.fm.toPre} (w : Sec (W.path a b).fm.toPre) (f : L → K) :
    (unm w).sub f = unm (W := W.sub f) (a := a.sub f) (b := b.sub f) (w.sub f) := rfl

end ComputationalPaths.DependentPath.Corner
