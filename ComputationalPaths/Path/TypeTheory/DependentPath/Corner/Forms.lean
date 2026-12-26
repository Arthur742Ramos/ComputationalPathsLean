/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Lines

/-!
# Types that remember how they were formed

Equal pair types can come from different types, so equality of two types says nothing about their
parts.  For the interpretation a type therefore carries its form (`Shp`): atomic, pairs, functions
or paths, with the forms of the parts.  Then types with the same form have the same parts
(`T.sig_inj`, `T.pi_inj`, `T.path_inj`).

* `T K`: a type over a stage with its form.
* `Dv K`: a value, a type with a section.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

/-- The form of a type. -/
inductive Shp : St → Type (u + 1)
  | atom {K : St} : Shp K
  | sig {K : St} (X : Fm.{u} K) (s : Shp K) (Y : Fam X.toPre)
      (t : {L : St} → (x : L → K) → X.fam x → Shp L) : Shp K
  | pi {K : St} (X : Fm.{u} K) (s : Shp K) (Y : Fam X.toPre)
      (t : {L : St} → (x : L → K) → X.fam x → Shp L) : Shp K
  | path {K : St} (X : Fm.{u} K) (s : Shp K) (a b : Sec X.toPre) : Shp K

/-- Change of stage. -/
def Shp.res (f : L → K) : Shp.{u} K → Shp.{u} L
  | .atom => .atom
  | .sig X s Y t => .sig (X.sub f) (s.res f) (Y.sub f) fun x u => t (f ∘ x) u
  | .pi X s Y t => .pi (X.sub f) (s.res f) (Y.sub f) fun x u => t (f ∘ x) u
  | .path X s a b => .path (X.sub f) (s.res f) (a.sub f) (b.sub f)

theorem Shp.res_id : ∀ {K : St} (s : Shp.{u} K), s.res id = s
  | _, .atom => rfl
  | _, .sig X s Y t => by rw [Shp.res, s.res_id]; rfl
  | _, .pi X s Y t => by rw [Shp.res, s.res_id]; rfl
  | _, .path X s a b => by rw [Shp.res, s.res_id]; rfl

theorem Shp.res_res : ∀ {K L M : St} (s : Shp.{u} K) (f : L → K) (g : M → L),
    (s.res f).res g = s.res (f ∘ g)
  | _, _, _, .atom, _, _ => rfl
  | _, _, _, .sig X s Y t, f, g => by simp only [Shp.res, s.res_res f g]; rfl
  | _, _, _, .pi X s Y t, f, g => by simp only [Shp.res, s.res_res f g]; rfl
  | _, _, _, .path X s a b, f, g => by simp only [Shp.res, s.res_res f g]; rfl

/-- A type with its form. -/
structure T (K : St) where
  fm : Fm.{u} K
  tag : {L : St} → (x : L → K) → Shp.{u} L
  tag_res : ∀ {L M : St} (f : M → L) (x : L → K), tag (x ∘ f) = (tag x).res f

/-- Change of stage. -/
@[reducible] def T.sub (X : T.{u} K) (f : L → K) : T.{u} L where
  fm := X.fm.sub f
  tag := fun x => X.tag (f ∘ x)
  tag_res := fun g x => X.tag_res g (f ∘ x)

theorem T.ext' {X Y : T.{u} K} (h : X.fm = Y.fm) (h' : X.tag id = Y.tag id) : X = Y := by
  have k : ∀ {L : St} (x : L → K), X.tag x = Y.tag x := fun x =>
    (X.tag_res x id).trans ((congrArg _ h').trans (Y.tag_res x id).symm)
  rcases X with ⟨X, s, _⟩; rcases Y with ⟨Y, t, _⟩
  cases h
  obtain rfl : @s = @t := by funext L x; exact k x
  rfl

/-- A type without a form. -/
def T.atom (X : Fm.{u} K) : T.{u} K := ⟨X, fun _ => .atom, fun _ _ => rfl⟩

theorem T.atom_sub (X : Fm.{u} K) (f : L → K) : (T.atom X).sub f = T.atom (X.sub f) := rfl

/-- The elements over a map. -/
abbrev T.el (X : T.{u} K) (x : L → K) : Type u := X.fm.fam x

/-- Families of types with form. -/
structure TFam (X : T.{u} K) where
  at' : {L : St} → (x : L → K) → X.el x → T.{u} L
  nat : ∀ {L M : St} (f : M → L) (x : L → K) (u : X.el x),
    at' (x ∘ f) (X.fm.res f u) = (at' x u).sub f

@[ext] theorem TFam.ext {X : T.{u} K} {Y Z : TFam X}
    (h : ∀ {L : St} (x : L → K) (u : X.el x), Y.at' x u = Z.at' x u) : Y = Z := by
  rcases Y with ⟨Y, _⟩; rcases Z with ⟨Z, _⟩
  obtain rfl : @Y = @Z := by funext L x u; exact h x u
  rfl

/-- Change of stage for families. -/
@[reducible] def TFam.sub {X : T.{u} K} (Y : TFam X) (f : L → K) : TFam (X.sub f) where
  at' := fun x u => Y.at' (f ∘ x) u
  nat := fun g x u => Y.nat g (f ∘ x) u

/-- Without the forms. -/
@[reducible] def TFam.fam {X : T.{u} K} (Y : TFam X) : Fam X.fm.toPre where
  at' := fun x u => (Y.at' x u).fm
  nat := fun f x u => congrArg T.fm (Y.nat f x u)

theorem TFam.tag_nat {X : T.{u} K} (Y : TFam X) (f : M → L) (x : L → K) (u : X.el x) :
    (Y.at' (x ∘ f) (X.fm.res f u)).tag id = ((Y.at' x u).tag id).res f := by
  rw [Y.nat]; exact (Y.at' x u).tag_res f id

section
variable (X : T.{u} K) (Y : TFam X) (a b : Sec X.fm.toPre)

/-- The type of pairs. -/
def T.sig : T.{u} K where
  fm := X.fm.sig Y.fam
  tag := fun x => .sig (X.fm.sub x) (X.tag x) (Y.fam.sub x) fun y u => (Y.at' (x ∘ y) u).tag id
  tag_res := fun f x => by rw [Shp.res, X.tag_res]; rfl

/-- The type of functions. -/
def T.pi : T.{u} K where
  fm := X.fm.pi Y.fam
  tag := fun x => .pi (X.fm.sub x) (X.tag x) (Y.fam.sub x) fun y u => (Y.at' (x ∘ y) u).tag id
  tag_res := fun f x => by rw [Shp.res, X.tag_res]; rfl

/-- The type of paths. -/
noncomputable def T.path : T.{u} K where
  fm := X.fm.path a b
  tag := fun x => .path (X.fm.sub x) (X.tag x) (a.sub x) (b.sub x)
  tag_res := fun f x => by rw [Shp.res, X.tag_res]; rfl

theorem T.sig_sub (f : L → K) : (X.sig Y).sub f = (X.sub f).sig (Y.sub f) := rfl
theorem T.pi_sub (f : L → K) : (X.pi Y).sub f = (X.sub f).pi (Y.sub f) := rfl
theorem T.path_sub (f : L → K) : (X.path a b).sub f = (X.sub f).path (a.sub f) (b.sub f) := rfl
end

theorem TFam.heq {X X' : T.{u} K} (h : X = X') {Y : TFam X} {Y' : TFam X'} (k : HEq Y.fam Y'.fam)
    (l : HEq (fun (L : St) (x : L → K) (u : X.el x) => (Y.at' x u).tag id)
      fun (L : St) (x : L → K) (u : X'.el x) => (Y'.at' x u).tag id) : HEq Y Y' := by
  subst h
  refine heq_of_eq (TFam.ext fun x u => T.ext' ?_ ?_)
  · exact congrArg (fun Z : Fam X.fm.toPre => Z.at' x u) (eq_of_heq k)
  · exact congrFun (congrFun (congrFun (eq_of_heq l) _) x) u

theorem T.sig_inj {X X' : T.{u} K} {Y : TFam X} {Y' : TFam X'} (h : X.sig Y = X'.sig Y') :
    X = X' ∧ HEq Y Y' := by
  have t := congrArg (fun A : T.{u} K => A.tag id) h
  injection t with _ h₁ h₂ h₃ h₄
  have k := T.ext' h₁ h₂
  exact ⟨k, TFam.heq k h₃ h₄⟩

theorem T.pi_inj {X X' : T.{u} K} {Y : TFam X} {Y' : TFam X'} (h : X.pi Y = X'.pi Y') :
    X = X' ∧ HEq Y Y' := by
  have t := congrArg (fun A : T.{u} K => A.tag id) h
  injection t with _ h₁ h₂ h₃ h₄
  have k := T.ext' h₁ h₂
  exact ⟨k, TFam.heq k h₃ h₄⟩

theorem T.path_inj {X X' : T.{u} K} {a b : Sec X.fm.toPre} {a' b' : Sec X'.fm.toPre}
    (h : X.path a b = X'.path a' b') : X = X' ∧ HEq a a' ∧ HEq b b' := by
  have t := congrArg (fun A : T.{u} K => A.tag id) h
  injection t with _ h₁ h₂ h₃ h₄
  exact ⟨T.ext' h₁ h₂, h₃, h₄⟩

/-! ## Values -/

/-- A type with an element. -/
structure Dv (K : St) where
  ty : T.{u} K
  el : Sec ty.fm.toPre

/-- Change of stage for values. -/
@[reducible] def Dv.sub (v : Dv.{u} K) (f : L → K) : Dv.{u} L := ⟨v.ty.sub f, v.el.sub f⟩

theorem Dv.sub_id (v : Dv.{u} K) : v.sub id = v := rfl
theorem Dv.sub_sub (v : Dv.{u} K) (f : L → K) (g : M → L) : (v.sub f).sub g = v.sub (f ∘ g) := rfl

/-- The value of an element of the fibre at the identity. -/
@[reducible] def T.dv (X : T.{u} K) (a : X.el id) : Dv.{u} K := ⟨X, X.fm.sec (f := id) a⟩

theorem Dv.eq_dv (v : Dv.{u} K) : v = v.ty.dv (v.el.val id) := by
  rcases v with ⟨X, a⟩; exact congrArg (Dv.mk X) (a.sec_val id).symm

theorem T.dv_sub (X : T.{u} K) (a : X.el id) (f : L → K) :
    (X.dv a).sub f = (X.sub f).dv (X.fm.res f a) :=
  congrArg (Dv.mk (X.sub f)) (X.fm.sec_sub a f).symm

theorem T.dv_congr {X Y : T.{u} K} (h : X = Y) {a : X.el id} {b : Y.el id} (k : HEq a b) :
    X.dv a = Y.dv b := by subst h; cases k; rfl

theorem T.dv_inj {X : T.{u} K} {a b : X.el id} (h : X.dv a = X.dv b) : a = b := by
  injection h with _ h
  have := congrArg (fun s : Sec X.fm.toPre => s.val id) h
  exact (X.fm.res_id a).symm.trans (this.trans (X.fm.res_id b))

theorem Dv.inj {X : T.{u} K} {a b : Sec X.fm.toPre} (h : Dv.mk X a = ⟨X, b⟩) : a = b := by
  injection h

/-- The value of an element of a fibre. -/
theorem TFam.dv_sub {X : T.{u} K} (Y : TFam X) {x : L → K} {u : X.el x} (a : Y.fam.D x u)
    (f : M → L) {u' : X.el (x ∘ f)} (h : u' = X.fm.res f u) :
    ((Y.at' x u).dv a).sub f = (Y.at' (x ∘ f) u').dv (Y.fam.rs f h a) := by
  subst h
  exact ((Y.at' x u).dv_sub a f).trans (T.dv_congr (Y.nat f x u).symm (Y.fam.rs_heq f rfl a).symm)

theorem Dv.path_congr {X X' : T.{u} K} {a b : Sec X.fm.toPre} {a' b' : Sec X'.fm.toPre}
    (h : Dv.mk X a = ⟨X', a'⟩) (h' : Dv.mk X b = ⟨X', b'⟩) : X.path a b = X'.path a' b' := by
  cases h; cases h'; rfl

end ComputationalPaths.DependentPath.Corner
