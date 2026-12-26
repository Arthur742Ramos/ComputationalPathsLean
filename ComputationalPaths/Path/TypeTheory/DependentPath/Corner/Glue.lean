/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Stages

/-!
# Trivial fibrations, and types that are glued along a map

* `Triv`: every partial element extends to a total one, in a way that is stable under change of
  stage.
* `Fibre w`: the fibres of a map of types `w`.  The map is an equivalence if they are trivial.
* `Glue w`: for a type `P`, a type `T` over a part of the base and a map `w` from `T` to `P`, the
  points of `P` with a preimage under `w` where `T` is.  Two such points are equal if both their
  values are (`GlueEl.ext`).
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St} {Γ : Psh.{v}}

/-! ## Trivial fibrations, the total presheaf, maps -/

/-- Partial elements over any sieve have total extensions. -/
structure Triv (A : Ty.{u} Γ) where
  ext : {K : St} → (γ : Γ.obj K) → (χ : Sieve K) → Part A γ χ → A.fam γ
  eq : ∀ {K : St} (γ : Γ.obj K) (χ : Sieve K) (s : Part A γ χ) {L : St} (f : L → K)
    (m : χ.mem f) {δ : Γ.obj L} (k : δ = Γ.res f γ), A.res f k (ext γ χ s) = s.val f m k
  nat : ∀ {K : St} (γ : Γ.obj K) (χ : Sieve K) (s : Part A γ χ) {L : St} (g : L → K)
    {δ : Γ.obj L} (k : δ = Γ.res g γ),
    A.res g k (ext γ χ s) = ext δ (χ.pull g) (s.pull g k _ fun _ h => h)

theorem Triv.nat' {A : Ty.{u} Γ} (F : Triv A) {γ : Γ.obj K} {χ : Sieve K} (s : Part A γ χ)
    (g : L → K) {δ : Γ.obj L} (k : δ = Γ.res g γ) {χ' : Sieve L}
    (h : ∀ {M : St} (f : M → L), χ'.mem f ↔ χ.mem (g ∘ f))
    {s' : Part A δ χ'} (hs : ∀ {M : St} (f : M → L) (i) (j) {η} (a) (b),
      s'.val f i (δ := η) a = s.val (g ∘ f) j b) :
    A.res g k (F.ext γ χ s) = F.ext δ χ' s' := by
  obtain rfl : χ' = χ.pull g := Sieve.ext (by funext M f; exact propext (h f))
  rw [F.nat]
  congr 1
  exact Part.ext fun f i => (hs f i _ _ _).symm

theorem tot_ext (P : Ty.{u} Γ) {x y : Σ γ : Γ.obj K, P.fam γ} (h : x.1 = y.1)
    (h' : P.res id (h.trans (Γ.res_id _).symm) y.2 = x.2) : x = y := by
  rcases x with ⟨γ, a⟩; rcases y with ⟨δ, b⟩
  cases h
  rw [P.res_id] at h'
  exact congrArg _ h'.symm

/-- The points of `Γ` with an element of `P`. -/
@[reducible] def tot (P : Ty.{u} Γ) : Psh.{max v u} where
  obj := fun K => Σ γ : Γ.obj K, P.fam γ
  res := fun f x => ⟨Γ.res f x.1, P.res f rfl x.2⟩
  res_id := fun _ => tot_ext P (Γ.res_id _) rfl
  res_res := fun f g x => tot_ext P (Γ.res_res ..)
    ((P.res_res (f ∘ g) id rfl _ (Γ.res_res f g x.1) x.2).trans
      (P.res_res f g rfl rfl (Γ.res_res f g x.1) x.2).symm)

theorem tot_snd {P : Ty.{u} Γ} {x : (tot P).obj K} {y : (tot P).obj L} {f : L → K}
    (h : y = (tot P).res f x) (k : y.1 = Γ.res f x.1) : y.2 = P.res f k x.2 := by cases h; rfl

theorem tot_mk {P : Ty.{u} Γ} {x : (tot P).obj K} {y : (tot P).obj L} {f : L → K}
    (k : y.1 = Γ.res f x.1) (h : y.2 = P.res f k x.2) : y = (tot P).res f x :=
  tot_ext P k ((P.res_res f id rfl _ k x.2).trans h.symm)

/-- Maps of types over the same presheaf. -/
structure Map (A : Ty.{u} Γ) (B : Ty.{w} Γ) where
  map : {K : St} → {γ : Γ.obj K} → A.fam γ → B.fam γ
  nat : ∀ {K L : St} {γ : Γ.obj K} (f : L → K) {δ : Γ.obj L} (h : δ = Γ.res f γ) (a : A.fam γ),
    map (A.res f h a) = B.res f h (map a)

section
variable {T P : Ty.{u} Γ} (w : Map T P)

theorem side_pr (e : Bool) (f : L → K) (γ : Γ.obj K) :
    Γ.res f γ = Γ.res (side e f) (Γ.res pr γ) := (Γ.res_res pr (side e f) γ).symm

/-- The points of the fibre of `w` at a point: an element with a path of its value to the point. -/
@[ext] structure FibreEl {K : St} (x : (tot P).obj K) where
  el : T.fam x.1
  path : P.fam (Γ.res pr x.1)
  left : P.res (side false id) ((Γ.res_id _).symm.trans (side_pr _ id x.1)) path = w.map el
  right : P.res (side true id) ((Γ.res_id _).symm.trans (side_pr _ id x.1)) path = x.2

/-- The fibres of a map, as a type over the points of its target. -/
def Fibre : Ty.{u} (tot P) where
  fam := FibreEl w
  res := fun {K L x} f {z} h a =>
    { el := T.res f (congrArg Sigma.fst h) a.el
      path := P.res (up f) ((congrArg (Γ.res pr) (congrArg Sigma.fst h)).trans
        ((Γ.res_res f pr x.1).trans (Γ.res_res pr (up f) x.1).symm)) a.path
      left := by
        have k : z.1 = Γ.res f x.1 := congrArg Sigma.fst h
        exact (P.res_res (up f) (side false id) _ _ (k.trans (side_pr false f x.1)) a.path).trans
          ((P.res_res (side false id) f _ k _ a.path).symm.trans
            ((congrArg (P.res f k) a.left).trans (w.nat f k a.el).symm))
      right := by
        have k : z.1 = Γ.res f x.1 := congrArg Sigma.fst h
        exact (P.res_res (up f) (side true id) _ _ (k.trans (side_pr true f x.1)) a.path).trans
          ((P.res_res (side true id) f _ k _ a.path).symm.trans
            ((congrArg (P.res f k) a.right).trans (tot_snd h k).symm)) }
  res_id := fun a h => FibreEl.ext (T.res_id ..) (P.res_id ..)
  res_res := fun f g _ _ _ _ _ a => FibreEl.ext (T.res_res ..) (P.res_res ..)

end

/-! ## Glue types -/

/-- A part of a presheaf. -/
structure Sub (Γ : Psh.{v}) where
  mem : {K : St} → Γ.obj K → Prop
  res : ∀ {K L : St} (f : L → K) {γ : Γ.obj K}, mem γ → mem (Γ.res f γ)

/-- The part as a presheaf. -/
@[reducible] def Sub.psh (Φ : Sub Γ) : Psh.{v} where
  obj := fun K => {γ : Γ.obj K // Φ.mem γ}
  res := fun f x => ⟨Γ.res f x.1, Φ.res f x.2⟩
  res_id := fun _ => Subtype.ext (Γ.res_id _)
  res_res := fun _ _ _ => Subtype.ext (Γ.res_res ..)

/-- The inclusion of the part. -/
@[reducible] def Sub.incl (Φ : Sub Γ) : Hom Φ.psh Γ := ⟨Subtype.val, fun _ _ => rfl⟩

/-- Where an element of `Γ` is in the part. -/
def Sub.sieve (Φ : Sub Γ) (γ : Γ.obj K) : Sieve K where
  mem := fun f => Φ.mem (Γ.res f γ)
  comp := fun {L M f} g h => by have := Φ.res g h; rwa [Γ.res_res] at this

variable {Φ : Sub Γ} {T : Ty.{u} Φ.psh} {P : Ty.{u} Γ} (w : Map T (P.sub Φ.incl))

/-- The points of the glued type.  This is a subtype and not a structure, so that it does not
depend on the presheaf `Γ` but only on the types over `γ`. -/
def GlueEl {K : St} (γ : Γ.obj K) : Type u :=
  {x : P.fam γ × ({L : St} → (f : L → K) → (h : Φ.mem (Γ.res f γ)) →
      T.fam (⟨Γ.res f γ, h⟩ : Φ.psh.obj L)) //
    (∀ {L M : St} (f : L → K) (g : M → L) (h : Φ.mem (Γ.res f γ)) (h' : Φ.mem (Γ.res (f ∘ g) γ)),
      T.res g (Subtype.ext (Γ.res_res f g γ).symm) (x.2 f h) = x.2 (f ∘ g) h') ∧
    ∀ {L : St} (f : L → K) (h : Φ.mem (Γ.res f γ)), w.map (x.2 f h) = P.res f rfl x.1}

namespace GlueEl
variable {w}

/-- The value in `P`. -/
def base {γ : Γ.obj K} (a : GlueEl w γ) : P.fam γ := a.1.1

/-- The value in `T`, where the point is in the part. -/
def part {γ : Γ.obj K} (a : GlueEl w γ) (f : L → K) (h : Φ.mem (Γ.res f γ)) :
    T.fam (⟨Γ.res f γ, h⟩ : Φ.psh.obj L) := a.1.2 f h

theorem res {γ : Γ.obj K} (a : GlueEl w γ) (f : L → K) (g : M → L) (h : Φ.mem (Γ.res f γ))
    (h' : Φ.mem (Γ.res (f ∘ g) γ)) :
    T.res g (Subtype.ext (Γ.res_res f g γ).symm) (a.part f h) = a.part (f ∘ g) h' := a.2.1 f g h h'

theorem comm {γ : Γ.obj K} (a : GlueEl w γ) (f : L → K) (h : Φ.mem (Γ.res f γ)) :
    w.map (a.part f h) = P.res f rfl a.base := a.2.2 f h

variable (w) in

/-- A point of the glued type from its two values. -/
def mk {γ : Γ.obj K} (base : P.fam γ) (part : {L : St} → (f : L → K) → (h : Φ.mem (Γ.res f γ)) →
      T.fam (⟨Γ.res f γ, h⟩ : Φ.psh.obj L))
    (res : ∀ {L M : St} (f : L → K) (g : M → L) (h : Φ.mem (Γ.res f γ))
      (h' : Φ.mem (Γ.res (f ∘ g) γ)),
      T.res g (Subtype.ext (Γ.res_res f g γ).symm) (part f h) = part (f ∘ g) h')
    (comm : ∀ {L : St} (f : L → K) (h : Φ.mem (Γ.res f γ)), w.map (part f h) = P.res f rfl base) :
    GlueEl w γ := ⟨(base, part), res, comm⟩

theorem ext {γ : Γ.obj K} {a b : GlueEl w γ} (h : a.base = b.base)
    (h' : ∀ {L : St} (f : L → K) (m : Φ.mem (Γ.res f γ)), a.part f m = b.part f m) : a = b := by
  refine Subtype.ext (Prod.ext h ?_)
  funext L f m; exact h' f m

/-- The element of `T` at a point given up to equality. -/
def at' {γ : Γ.obj K} (a : GlueEl w γ) (f : L → K) {δ : Φ.psh.obj L} (h : δ.1 = Γ.res f γ) :
    T.fam δ :=
  T.res id (Subtype.ext (h.trans (Γ.res_id _).symm)) (a.part f (h ▸ δ.2))

theorem at'_rfl {γ : Γ.obj K} (a : GlueEl w γ) (f : L → K) (h : Φ.mem (Γ.res f γ)) :
    a.at' f (δ := ⟨Γ.res f γ, h⟩) rfl = a.part f h := T.res_id ..

theorem res_at' {γ : Γ.obj K} (a : GlueEl w γ) (f : L → K) (g : M → L) {δ : Φ.psh.obj L}
    (h : δ.1 = Γ.res f γ) {ε : Φ.psh.obj M} (k : ε = Φ.psh.res g δ) (l : ε.1 = Γ.res (f ∘ g) γ) :
    T.res g k (a.at' f h) = a.at' (f ∘ g) l := by
  rcases δ with ⟨δ, i⟩; rcases ε with ⟨ε, j⟩
  cases h; cases l
  rw [at'_rfl, at'_rfl]; exact a.res ..

theorem map_at' {γ : Γ.obj K} (a : GlueEl w γ) (f : L → K) {δ : Φ.psh.obj L}
    (h : δ.1 = Γ.res f γ) : w.map (a.at' f h) = P.res f h a.base := by
  rcases δ with ⟨δ, i⟩
  cases h
  rw [at'_rfl]; exact a.comm ..

end GlueEl

/-- The glued type: `P`, with a preimage under `w` over the part where `T` is. -/
def Glue : Ty.{u} Γ where
  fam := GlueEl w
  res := fun {_ _ γ} f {_} h a =>
    GlueEl.mk w (P.res f h a.base)
      (fun g m => a.at' (f ∘ g) ((congrArg (Γ.res g) h).trans (Γ.res_res ..)))
      (fun g g' m m' => a.res_at' ..)
      (fun g m => (a.map_at' ..).trans (P.res_res ..).symm)
  res_id := fun a h => GlueEl.ext (P.res_id ..) fun f m => by
    exact GlueEl.at'_rfl a f m
  res_res := fun f g _ _ h _ k a => GlueEl.ext (P.res_res ..) fun f' _ =>
    a.res_at' (f ∘ g ∘ f') id
      ((congrArg (Γ.res (g ∘ f')) h).trans (Γ.res_res f (g ∘ f') _)) _
      ((congrArg (Γ.res f') k).trans (Γ.res_res (f ∘ g) f' _))

end ComputationalPaths.DependentPath.Corner
