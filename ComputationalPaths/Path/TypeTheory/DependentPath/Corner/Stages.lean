/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.Basic.Logic.Basic
import Mathlib.Tactic.Common

/-!
# Stages of corners, and types with composition

A stage (`St`) is a cube of corners, and every function between the corners of two stages is a
map. Presheaves on the stages (`Psh`) and types over them (`Ty`) are the material for a model of
the dependent calculus with functions and a univalent universe.

* `Fib`: composition.  A partial element on an open box over a line has a value at the other end,
  it extends the box (`Fib.ext`), and it is stable under change of stage (`Fib.nat`).
* `Fib.fill`: so there is a value over the whole line, with the box as its restriction
  (`Fib.fill_ext`) and the composite as its end (`Fib.fill_end`).

A map between stages can merge corners in any way, so the interval has reversals, connections and
diagonals.  The construction is that of cubical type theory (Cohen, Coquand, Huber and Mörtberg),
with the axioms of Orton and Pitts for the interval and for partial elements.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w

/-- The stages: cubes of corners.  Every function between the corners of two stages is a map. -/
inductive St : Type
  /-- One corner. -/
  | one
  /-- Two copies of `K`: a line over `K`. -/
  | dbl (K : St)

/-- The corners of a stage. -/
def St.El : St → Type
  | .one => Unit
  | .dbl K => K.El × Bool

instance : CoeSort St Type := ⟨St.El⟩

/-- Every stage has a corner. -/
def St.elt : (K : St) → K
  | .one => ()
  | .dbl K => (K.elt, false)

variable {K L M N : St}

/-- `f` with the last coordinate kept. -/
def up (f : L → K) : St.dbl L → St.dbl K := fun x => (f x.1, x.2)
/-- The side `e` over `f`. -/
def side (e : Bool) (f : L → K) : L → St.dbl K := fun l => (f l, e)

/-- The projection that forgets the last coordinate. -/
def pr : St.dbl K → K := fun x => x.1

/-- A presheaf on the stages. -/
structure Psh where
  obj : St → Type v
  res : {K L : St} → (L → K) → obj K → obj L
  res_id : ∀ {K} (x : obj K), res id x = x
  res_res : ∀ {K L M : St} (f : L → K) (g : M → L) (x : obj K), res g (res f x) = res (f ∘ g) x

/-- The presheaf of the maps into a stage. -/
@[reducible] def y (K : St) : Psh.{0} where
  obj := fun L => L → K
  res := fun f x => x ∘ f
  res_id := fun _ => rfl
  res_res := fun _ _ _ => rfl

theorem Psh.split (Γ : Psh.{v}) (f : L → K) (g : M → L) {γ : Γ.obj K} {δ : Γ.obj M}
    (h : δ = Γ.res (f ∘ g) γ) : δ = Γ.res g (Γ.res f γ) := h.trans (Γ.res_res f g γ).symm

theorem Psh.join (Γ : Psh.{v}) (f : L → K) (g : M → L) {γ : Γ.obj K} {δ : Γ.obj M}
    (h : δ = Γ.res g (Γ.res f γ)) : δ = Γ.res (f ∘ g) γ := h.trans (Γ.res_res f g γ)

/-- Types over a presheaf.  Restriction takes the index of the result with a proof. -/
structure Ty (Γ : Psh.{v}) where
  fam : {K : St} → Γ.obj K → Type u
  res : {K L : St} → {γ : Γ.obj K} → (f : L → K) → {δ : Γ.obj L} → δ = Γ.res f γ → fam γ → fam δ
  res_id : ∀ {K} {γ : Γ.obj K} (a : fam γ) (h : γ = Γ.res id γ), res id h a = a
  res_res : ∀ {K L M : St} {γ : Γ.obj K} (f : L → K) (g : M → L) {δ : Γ.obj L} {ε : Γ.obj M}
    (h : δ = Γ.res f γ) (h' : ε = Γ.res g δ) (k : ε = Γ.res (f ∘ g) γ) (a : fam γ),
    res g h' (res f h a) = res (f ∘ g) k a

/-- Maps of presheaves. -/
structure Hom (Δ : Psh.{w}) (Γ : Psh.{v}) where
  map : {K : St} → Δ.obj K → Γ.obj K
  nat : ∀ {K L : St} (f : L → K) (x : Δ.obj K), map (Δ.res f x) = Γ.res f (map x)

/-- Change of base. -/
@[reducible] def Ty.sub {Δ : Psh.{w}} {Γ : Psh.{v}} (A : Ty.{u} Γ) (σ : Hom Δ Γ) : Ty.{u} Δ where
  fam := fun x => A.fam (σ.map x)
  res := fun f _ h a => A.res f (h ▸ σ.nat f _) a
  res_id := fun a _ => A.res_id a _
  res_res := fun f g _ _ _ _ _ a => A.res_res f g _ _ _ a

/-- A set of maps into `K` that is closed under composition: a part of the stage. -/
@[ext] structure Sieve (K : St) where
  mem : {L : St} → (L → K) → Prop
  comp : ∀ {L M : St} {f : L → K} (g : M → L), mem f → mem (f ∘ g)

/-- The preimage of a part. -/
def Sieve.pull (χ : Sieve K) (g : L → K) : Sieve L where
  mem := fun f => χ.mem (g ∘ f)
  comp := fun h m => χ.comp h m

/-- The union of two parts. -/
def Sieve.or (χ ψ : Sieve K) : Sieve K where
  mem := fun f => χ.mem f ∨ ψ.mem f
  comp := fun g h => h.imp (χ.comp g) (ψ.comp g)

/-- The empty part. -/
def Sieve.bot : Sieve K where
  mem := fun _ => False
  comp := fun _ h => h

/-- The side `e` of the interval. -/
def Sieve.at (e : Bool) : Sieve (St.dbl K) where
  mem := fun f => ∀ l, (f l).2 = e
  comp := fun g h l => h (g l)

/-- The open box: `χ` times the interval, and the side `e`. -/
abbrev Sieve.box (χ : Sieve K) (e : Bool) : Sieve (St.dbl K) := (χ.pull pr).or (.at e)

section
variable {Γ : Psh.{v}} (A : Ty.{u} Γ)

/-- A partial element over the sieve `ψ`. -/
structure Part (γ : Γ.obj K) (ψ : Sieve K) where
  val : {L : St} → (f : L → K) → ψ.mem f → {δ : Γ.obj L} → δ = Γ.res f γ → A.fam δ
  res : ∀ {L M : St} (f : L → K) (g : M → L) (h : ψ.mem f) (h' : ψ.mem (f ∘ g)) {δ : Γ.obj L}
    {ε : Γ.obj M} (k : δ = Γ.res f γ) (l : ε = Γ.res g δ) (m : ε = Γ.res (f ∘ g) γ),
    A.res g l (val f h k) = val (f ∘ g) h' m

variable {A}

@[ext] theorem Part.ext {γ : Γ.obj K} {ψ : Sieve K} {s t : Part A γ ψ}
    (h : ∀ {L : St} (f : L → K) (m : ψ.mem f), s.val f m rfl = t.val f m rfl) : s = t := by
  cases s with | mk s _ => cases t with | mk t _ =>
  congr
  funext L f m δ k
  cases k
  exact h f m

/-- Pull back along `g`. -/
def Part.pull {γ : Γ.obj K} {ψ : Sieve K} (s : Part A γ ψ) (g : L → K) {δ : Γ.obj L}
    (k : δ = Γ.res g γ) (ψ' : Sieve L) (h : ∀ {M : St} (f : M → L), ψ'.mem f → ψ.mem (g ∘ f)) :
    Part A δ ψ' where
  val := fun f m _ l => s.val (g ∘ f) (h f m) (by rw [l, k, Γ.res_res])
  res := fun f f' m m' _ _ _ _ _ => s.res (g ∘ f) f' (h f m) (h _ m') _ _ _

/-- A total element as a partial one. -/
def Part.of {γ : Γ.obj K} (a : A.fam γ) (ψ : Sieve K) : Part A γ ψ where
  val := fun f _ _ k => A.res f k a
  res := fun f g _ _ _ _ _ _ _ => A.res_res f g _ _ _ a

open Classical in
/-- Two partial elements that agree. -/
noncomputable def Part.or {γ : Γ.obj K} {ψ χ : Sieve K} (s : Part A γ ψ) (t : Part A γ χ)
    (h : ∀ {L : St} (f : L → K) (m : ψ.mem f) (m' : χ.mem f), s.val f m rfl = t.val f m' rfl) :
    Part A γ (ψ.or χ) where
  val := fun f m _ k => if l : ψ.mem f then s.val f l k else t.val f (m.resolve_left l) k
  res := fun f g m m' δ ε k l n => by
    cases k
    by_cases i : ψ.mem f
    · rw [dif_pos i, dif_pos (ψ.comp g i)]; exact s.res ..
    · rw [dif_neg i]
      have j := t.res f g (m.resolve_left i) (χ.comp g (m.resolve_left i)) rfl l n
      by_cases i' : ψ.mem (f ∘ g)
      · rw [dif_pos i', j]; cases n; exact (h _ i' _).symm
      · rw [dif_neg i']; exact j

theorem Part.or_left {γ : Γ.obj K} {ψ χ : Sieve K} (s : Part A γ ψ) (t : Part A γ χ) (h)
    (f : L → K) (m : ψ.mem f) (m') {δ} (k : δ = Γ.res f γ) :
    (s.or t h).val f m' k = s.val f m k := dif_pos m

theorem Part.or_right {γ : Γ.obj K} {ψ χ : Sieve K} (s : Part A γ ψ) (t : Part A γ χ) (h)
    (f : L → K) (m : χ.mem f) (m') {δ} (k : δ = Γ.res f γ) :
    (s.or t h).val f m' k = t.val f m k := by
  cases k
  by_cases i : ψ.mem f
  · exact (dif_pos i).trans (h f i m)
  · exact dif_neg i

variable (A)

/-- Composition: a partial element on an open box over a line has a value at the other end. -/
structure Fib where
  comp : {K : St} → (γ : Γ.obj (St.dbl K)) → (χ : Sieve K) → (e : Bool) → Part A γ (χ.box e) →
    {δ : Γ.obj K} → δ = Γ.res (side (!e) id) γ → A.fam δ
  ext : ∀ {K : St} (γ : Γ.obj (St.dbl K)) (χ : Sieve K) (e : Bool) (s : Part A γ (χ.box e))
    {δ : Γ.obj K} (k : δ = Γ.res (side (!e) id) γ) {L : St} (f : L → K) (m : χ.mem f)
    {ε : Γ.obj L} (l : ε = Γ.res f δ) (n : ε = Γ.res (side (!e) f) γ),
    A.res f l (comp γ χ e s k) = s.val (side (!e) f) (.inl m) n
  nat : ∀ {K : St} (γ : Γ.obj (St.dbl K)) (χ : Sieve K) (e : Bool) (s : Part A γ (χ.box e))
    {δ : Γ.obj K} (k : δ = Γ.res (side (!e) id) γ) {L : St} (g : L → K)
    {γ' : Γ.obj (St.dbl L)} (l : γ' = Γ.res (up g) γ) {ε : Γ.obj L} (m : ε = Γ.res g δ)
    (n : ε = Γ.res (side (!e) id) γ'),
    A.res g m (comp γ χ e s k) = comp γ' (χ.pull g) e (s.pull (up g) l _ fun _ h => h) n

end

/-! ## Filling -/

variable {Γ : Psh.{v}} {A : Ty.{u} Γ}

theorem Part.val_congr {γ : Γ.obj K} {ψ : Sieve K} (s : Part A γ ψ) {f f' : L → K} (h : f = f')
    (m m') {δ : Γ.obj L} (k k') : s.val f m (δ := δ) k = s.val f' m' k' := by subst h; rfl

theorem Ty.res_congr {γ : Γ.obj K} {f f' : L → K} (h : f = f') {δ : Γ.obj L} (k k') (a : A.fam γ) :
    A.res f (δ := δ) k a = A.res f' k' a := by subst h; rfl

namespace Fib
variable (F : Fib A)

theorem nat' {γ : Γ.obj (St.dbl K)} {χ : Sieve K} {e : Bool} {s : Part A γ (χ.box e)}
    {δ : Γ.obj K} (k : δ = Γ.res (side (!e) id) γ) (g : L → K)
    {γ' : Γ.obj (St.dbl L)} (l : γ' = Γ.res (up g) γ) {ε : Γ.obj L} (m : ε = Γ.res g δ)
    (n : ε = Γ.res (side (!e) id) γ') {χ' : Sieve L} (h : ∀ {M : St} (f : M → L),
    χ'.mem f ↔ χ.mem (g ∘ f))
    {s' : Part A γ' (χ'.box e)} (hs : ∀ {M : St} (f : M → St.dbl L) (i) (j) {η} (a) (b),
      s'.val f i (δ := η) a = s.val (up g ∘ f) j b) :
    A.res g m (F.comp γ χ e s k) = F.comp γ' χ' e s' n := by
  obtain rfl : χ' = χ.pull g := Sieve.ext (by funext M f; exact propext (h f))
  rw [F.nat γ χ e s k g l m n]
  congr 1
  exact Part.ext fun f i => (hs f i _ _ _).symm

theorem congr {γ : Γ.obj (St.dbl K)} {χ χ' : Sieve K} {e : Bool} {s : Part A γ (χ.box e)}
    {δ : Γ.obj K} (k : δ = Γ.res (side (!e) id) γ)
    (h : ∀ {M : St} (f : M → K), χ'.mem f ↔ χ.mem f)
    {s' : Part A γ (χ'.box e)} (hs : ∀ {M : St} (f : M → St.dbl K) (i) (j) {η} (a) (b),
      s'.val f i (δ := η) a = s.val f j b) :
    F.comp γ χ e s k = F.comp γ χ' e s' k :=
  (A.res_id _ (Γ.res_id _).symm).symm.trans
    (F.nat' k id (Γ.res_id _).symm (Γ.res_id _).symm k h hs)

/-- The square that shrinks to the side `e`. -/
def conn (e : Bool) : St.dbl (St.dbl K) → St.dbl K := fun x => (x.1.1, if x.2 = e then e else x.1.2)

theorem conn_side (e : Bool) (f : L → St.dbl K) : conn e ∘ side (!e) f = f := by
  funext l; cases e <;> rfl

theorem conn_mem {χ : Sieve K} {e : Bool} {f : L → St.dbl (St.dbl K)}
    (h : (Sieve.box (χ.box e) e).mem f) : (χ.box e).mem (conn e ∘ f) := by
  rcases h with (h | h) | h
  · exact .inl h
  · refine .inr fun l => ?_
    have := h l
    change (f l).1.2 = e at this
    change (if _ then _ else (f l).1.2) = e
    rw [this, ite_self]
  · exact .inr fun l => if_pos (h l)

/-- The value over the whole line. -/
def fill (γ : Γ.obj (St.dbl K)) (χ : Sieve K) (e : Bool) (s : Part A γ (χ.box e)) : A.fam γ :=
  F.comp (Γ.res (conn e) γ) (χ.box e) e (s.pull (conn e) rfl _ fun _ => conn_mem)
    (by rw [Γ.res_res, conn_side, Γ.res_id])

theorem fill_ext (γ : Γ.obj (St.dbl K)) (χ : Sieve K) (e : Bool) (s : Part A γ (χ.box e))
    (f : L → St.dbl K) (m) {ε : Γ.obj L} (l : ε = Γ.res f γ) :
    A.res f l (F.fill γ χ e s) = s.val f m l := by
  rw [fill, F.ext _ _ _ _ _ f m l (by rw [Γ.res_res, conn_side, l])]
  exact s.val_congr (conn_side e f) _ _ _ _

theorem fill_nat (γ : Γ.obj (St.dbl K)) (χ : Sieve K) (e : Bool) (s : Part A γ (χ.box e))
    (g : L → K) {γ' : Γ.obj (St.dbl L)} (l : γ' = Γ.res (up g) γ) {χ' : Sieve L}
    (h : ∀ {M : St} (f : M → L), χ'.mem f ↔ χ.mem (g ∘ f))
    {s' : Part A γ' (χ'.box e)} (hs : ∀ {M : St} (f : M → St.dbl L) (i) (j) {η} (a) (b),
      s'.val f i (δ := η) a = s.val (up g ∘ f) j b) :
    A.res (up g) l (F.fill γ χ e s) = F.fill γ' χ' e s' := by
  refine F.nat' _ (up g) ?_ l _ (fun f => or_congr (h _) Iff.rfl) fun f i j _ a b => hs _ _ _ _ _
  rw [l, Γ.res_res, Γ.res_res]; rfl

theorem fill_end (γ : Γ.obj (St.dbl K)) (χ : Sieve K) (e : Bool) (s : Part A γ (χ.box e))
    {δ : Γ.obj K} (k : δ = Γ.res (side (!e) id) γ) :
    A.res (side (!e) id) k (F.fill γ χ e s) = F.comp γ χ e s k := by
  have E : conn (K := K) e ∘ up (side (!e) id) = id := by
    funext x; rcases x with ⟨x, i⟩; cases e <;> cases i <;> rfl
  refine F.nat' (χ := χ.box e) _ (side (!e) id) ?_ k k (fun {M} f => ⟨Or.inl, fun h => ?_⟩)
    fun f i j _ a b => ?_
  · rw [Γ.res_res, E, Γ.res_id]
  · exact h.elim (fun h => h) fun h => by have := h M.elt; cases e <;> cases this
  · exact s.val_congr (congrArg (· ∘ f) E.symm) _ _ _ _

end Fib

end ComputationalPaths.DependentPath.Corner
