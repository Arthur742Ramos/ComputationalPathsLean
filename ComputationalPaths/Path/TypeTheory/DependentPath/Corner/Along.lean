/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Glue

/-!
# Transport along a line of points

* `Trans.lift`, `Trans.tr`: the lift of an element along a line, and its end.
* `Trans.Lines`: a natural family of lines, and `Trans.along`, the map of types that transport
  along the lines gives.
* `Trans.sqE`: for a point of a fibre of this map, a square with the lift, the path and the given
  element on its sides.  `AlongTriv.lean` uses it to show that the fibres are trivial.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St} {Δ : Psh.{v}} {D : Ty.{u} Δ} (F : Fib D)

namespace Trans

theorem side_of {i : Bool} {g : L → St.dbl K} (m : (Sieve.at i).mem g) :
    g = side i id ∘ pr ∘ g := funext fun l => Prod.ext rfl (m l)

/-- An element over one side. -/
def start {γ : Δ.obj (St.dbl K)} {i : Bool} {δ : Δ.obj K} (h : δ = Δ.res (side i id) γ)
    (t : D.fam δ) : Part D γ (Sieve.bot.box i) where
  val := fun g m _ l => D.res (pr ∘ g) (by
    have m' : (Sieve.at i).mem g := m.resolve_left id
    rw [l, h, Δ.res_res]; exact congrArg (Δ.res · γ) (side_of m')) t
  res := fun g g' m m' _ _ _ _ _ => D.res_res (pr ∘ g) g' _ _ _ t

section
variable {γ : Δ.obj (St.dbl K)} {i j : Bool} (hij : (!i) = j)
variable {δ : Δ.obj K} (h : δ = Δ.res (side i id) γ) (t : D.fam δ)

/-- The lift of an element along the line. -/
def lift : D.fam γ := F.fill γ .bot i (start h t)

theorem lift_side {δ' : Δ.obj L} (g : L → St.dbl K) (m : (Sieve.at i).mem g) (k : δ' = Δ.res g γ)
    (k' : δ' = Δ.res (pr ∘ g) δ) : D.res g k (lift F h t) = D.res (pr ∘ g) k' t :=
  F.fill_ext _ _ _ _ g (.inr m) k

theorem lift_nat (g : L → K) {γ' : Δ.obj (St.dbl L)} (k : γ' = Δ.res (up g) γ) {δ' : Δ.obj L}
    (k' : δ' = Δ.res g δ) (h' : δ' = Δ.res (side i id) γ') :
    D.res (up g) k (lift F h t) = lift F h' (D.res g k' t) :=
  F.fill_nat _ _ _ _ g k (fun _ => Iff.rfl) fun f _ _ _ _ _ => D.res_res g (pr ∘ f) _ _ _ t

/-- The element at the other end. -/
def tr {ε : Δ.obj K} (k : ε = Δ.res (side j id) γ) : D.fam ε :=
  D.res (side j id) k (lift F h t)

theorem tr_nat (g : L → K) {γ' : Δ.obj (St.dbl L)} (k : γ' = Δ.res (up g) γ) {δ' : Δ.obj L}
    (k' : δ' = Δ.res g δ) (h' : δ' = Δ.res (side i id) γ') {ε : Δ.obj K}
    (l : ε = Δ.res (side j id) γ) {ε' : Δ.obj L} (m : ε' = Δ.res g ε)
    (l' : ε' = Δ.res (side j id) γ') :
    D.res g m (tr F h t l) = tr F h' (D.res g k' t) l' := by
  have q : ε' = Δ.res (side j g) γ := by rw [m, l, Δ.res_res]; rfl
  exact (D.res_res (side j id) g _ _ q _).trans ((D.res_res (up g) (side j id) _ _ q _).symm.trans
    (congrArg (D.res (side j id) l') (lift_nat F h t g k k' h')))

end

/-! ## The square of a point of the fibre -/

section
variable {γ : Δ.obj (St.dbl K)} {i j : Bool} (hij : (!i) = j)
variable {δ : Δ.obj K} (h : δ = Δ.res (side i id) γ) (t : D.fam δ)
variable {ε : Δ.obj K} (k : ε = Δ.res (side j id) γ) {η : Δ.obj (St.dbl K)} (l : η = Δ.res pr ε)
variable (p : D.fam η) (hp : ∀ {ε' : Δ.obj K} (q : ε' = Δ.res (side false id) η)
  (q' : ε' = Δ.res (side j id) γ), D.res (side false id) q p = tr F h t q')

/-- Exchange of the last two coordinates, with the first of them forgotten. -/
def nu : St.dbl (St.dbl M) → St.dbl M := fun x => (x.1.1, x.2)

include k l in
theorem sq_ix {g : L → St.dbl (St.dbl K)} (m : ((Sieve.at j).pull pr).mem g) {δ' : Δ.obj L}
    (n : δ' = Δ.res g (Δ.res pr γ)) : δ' = Δ.res (nu ∘ g) η := by
  rw [n, l, k]; simp only [Δ.res_res]
  exact congrArg (Δ.res · γ) (side_of m)

/-- The path, on the end of the line. -/
def sqP : Part D (Δ.res pr γ) ((Sieve.at j).pull pr) where
  val := fun g m _ n => D.res (nu ∘ g) (sq_ix k l m n) p
  res := fun g g' _ _ _ _ _ _ _ => D.res_res (nu ∘ g) g' _ _ _ p

/-- The lift, on the other sides. -/
def sqL : Part D (Δ.res pr γ) (((Sieve.at i).pull pr).or (.at false)) :=
  .of (D.res pr rfl (lift F h t)) _

include hij hp in
theorem sq_agree (g : L → St.dbl (St.dbl K)) (m : ((Sieve.at j).pull pr).mem g)
    (m' : (((Sieve.at i).pull pr).or (.at false)).mem g) :
    (sqP k l p).val g m rfl = (sqL F h t).val g m' rfl := by
  rcases m' with m' | m'
  · have a := m (St.elt _); have b := m' (St.elt _)
    change (g _).1.2 = j at a; change (g _).1.2 = i at b
    subst hij; rw [a] at b; exact absurd b (by cases i <;> decide)
  · have e : g = side false (side j id) ∘ (fun l => (g l).1.1) :=
      funext fun l => Prod.ext (Prod.ext rfl (m l)) (m' l)
    have q₀ : Δ.res (side j id) γ = Δ.res (side false id) η := by
      rw [l, k]; simp only [Δ.res_res]; rfl
    have q₁ : Δ.res g (Δ.res pr γ) = Δ.res (fun l => (g l).1.1) (Δ.res (side j id) γ) := by
      simp only [Δ.res_res]; exact congrArg (Δ.res · γ) (congrArg (pr ∘ ·) e)
    have E := congrArg (D.res (fun l => (g l).1.1) q₁) (hp q₀ rfl)
    have q₂ : Δ.res g (Δ.res pr γ) = Δ.res (side false (fun l => (g l).1.1)) η := by
      rw [q₁, q₀, Δ.res_res]; rfl
    have q₃ : Δ.res g (Δ.res pr γ) = Δ.res (side j (fun l => (g l).1.1)) γ := by
      rw [q₁, Δ.res_res]; rfl
    have h₁ : nu ∘ g = side false (fun l => (g l).1.1) := funext fun l => Prod.ext rfl (m' l)
    have h₂ : pr ∘ g = side j (fun l => (g l).1.1) := funext fun l => Prod.ext rfl (m l)
    refine (D.res_congr h₁ _ q₂ p).trans (Eq.trans ?_ (((D.res_res pr g rfl rfl
      (Δ.res_res pr g γ) _).trans (D.res_congr h₂ _ q₃ _)).symm))
    exact (D.res_res (side false id) _ _ _ _ p).symm.trans
        (E.trans (D.res_res (side j id) _ _ _ _ _))

/-- The square with the lift, the path and the given element on its sides. -/
noncomputable def sq : D.fam (Δ.res pr γ : Δ.obj (St.dbl (St.dbl K))) :=
  F.fill _ ((Sieve.at j).or (.at i)) false
    (((sqP k l p).or (sqL F h t) (sq_agree F hij h t k l p hp)).pull id (Δ.res_id _).symm _
      fun _ m => by
        rcases m with (m | m) | m
        · exact .inl m
        · exact .inr (.inl m)
        · exact .inr (.inr m))

theorem sq_path (g : L → St.dbl (St.dbl K)) (m : ((Sieve.at j).pull pr).mem g) {δ' : Δ.obj L}
    (n : δ' = Δ.res g (Δ.res pr γ)) (n' : δ' = Δ.res (nu ∘ g) η) :
    D.res g n (sq F hij h t k l p hp) = D.res (nu ∘ g) n' p := by
  have m' : (((Sieve.at (K := K) j).or (.at i)).box false).mem g := Or.inl (Or.inl m)
  exact (F.fill_ext _ _ _ _ g m' n).trans
    (Part.or_left _ _ (sq_agree F hij h t k l p hp) g m (.inl m) n)

theorem sq_lift (g : L → St.dbl (St.dbl K)) (m : (((Sieve.at i).pull pr).or (.at false)).mem g)
    {δ' : Δ.obj L} (n : δ' = Δ.res g (Δ.res pr γ)) (n' : δ' = Δ.res (pr ∘ g) γ) :
    D.res g n (sq F hij h t k l p hp) = D.res (pr ∘ g) n' (lift F h t) := by
  have m' : (((Sieve.at (K := K) j).or (.at i)).box false).mem g :=
    m.elim (fun m => .inl (.inr m)) .inr
  exact (F.fill_ext _ _ _ _ g m' n).trans
    ((Part.or_right _ _ (sq_agree F hij h t k l p hp) g m (.inr m) n).trans (D.res_res ..))

end

theorem sq_congr {γ γ' : Δ.obj (St.dbl K)} {i j : Bool} (hij : (!i) = j)
    {δ : Δ.obj K} (h) (h') (t : D.fam δ) {ε : Δ.obj K} (k) (k') {η : Δ.obj (St.dbl K)} (l)
    (p : D.fam η) (hp hp') (e : γ = γ') (n : Δ.res pr γ = Δ.res id (Δ.res pr γ')) :
    D.res id n (sq F hij (γ := γ') (i := i) (j := j) h' t (ε := ε) k' l p hp') =
      sq F hij (γ := γ) h t k l p hp := by
  subst e; exact D.res_id _ _

theorem sq_nat {γ : Δ.obj (St.dbl K)} {i j : Bool} (hij : (!i) = j)
    {δ : Δ.obj K} (h : δ = Δ.res (side i id) γ) (t : D.fam δ) {ε : Δ.obj K}
    (k : ε = Δ.res (side j id) γ) {η : Δ.obj (St.dbl K)} (l : η = Δ.res pr ε) (p : D.fam η) (hp)
    (g : L → K) {γ' : Δ.obj (St.dbl L)} (e : γ' = Δ.res (up g) γ)
    {δ' : Δ.obj L} (h' : δ' = Δ.res (side i id) γ') (e₁ : δ' = Δ.res g δ) {ε' : Δ.obj L}
    (k' : ε' = Δ.res (side j id) γ') {η' : Δ.obj (St.dbl L)} (l' : η' = Δ.res pr ε')
    (e₂ : η' = Δ.res (up g) η) (hp')
    (n : Δ.res pr γ' = Δ.res (up (up g)) (Δ.res pr γ)) :
    D.res (up (up g)) n (sq F hij h t k l p hp) =
      sq F hij h' (D.res g e₁ t) k' l' (D.res (up g) e₂ p) hp' := by
  refine F.fill_nat _ _ _ _ (up g) n (fun _ => Iff.rfl) fun f i₁ j₁ δ₁ a b => ?_
  by_cases m : ((Sieve.at j).pull pr).mem f
  · have m' : ((Sieve.at j).pull pr).mem (up (up g) ∘ f) := m
    refine (Part.or_left _ _ (sq_agree F hij h' _ k' l' _ hp') f m (.inl m) a).trans
      (Eq.trans ?_ (Part.or_left _ _ (sq_agree F hij h t k l p hp) (up (up g) ∘ f) m'
          (.inl m') b).symm)
    exact D.res_res (up g) (nu ∘ f) _ _ _ p
  · have m₁ : (((Sieve.at i).pull pr).or (.at false)).mem f := by
      rcases i₁ with (c | c) | c
      · exact absurd c m
      · exact .inl c
      · exact .inr c
    have m₂ : (((Sieve.at i).pull pr).or (.at false)).mem (up (up g) ∘ f) := m₁
    refine (Part.or_right _ _ (sq_agree F hij h' _ k' l' _ hp') f m₁ (.inr m₁) a).trans
      (Eq.trans ?_
        (Part.or_right _ _ (sq_agree F hij h t k l p hp) (up (up g) ∘ f) m₂ (.inr m₂) b).symm)
    change D.res f a (D.res pr rfl _) = D.res (up (up g) ∘ f) b (D.res pr rfl _)
    rw [← lift_nat F h t g e e₁ h']
    refine (congrArg (D.res f a) (D.res_res (up g) pr _ _ (n.trans (Δ.res_res ..)) _)).trans ?_
    refine (D.res_res (up g ∘ pr) f _ _ ((b.trans (Δ.res_res ..))) _).trans ?_
    exact (D.res_res pr (up (up g) ∘ f) _ _ _ _).symm

/-! ## The equivalence -/

/-- A natural family of lines. -/
structure Lines (Ξ : Psh.{w}) (Δ : Psh.{v}) where
  map : {K : St} → Ξ.obj K → Δ.obj (St.dbl K)
  nat : ∀ {K L : St} (f : L → K) (x : Ξ.obj K), map (Ξ.res f x) = Δ.res (up f) (map x)

/-- One end of the lines. -/
@[reducible] def Lines.at {Ξ : Psh.{w}} (ℓ : Lines Ξ Δ) (i : Bool) : Hom Ξ Δ where
  map := fun x => Δ.res (side i id) (ℓ.map x)
  nat := fun f x => by rw [ℓ.nat, Δ.res_res, Δ.res_res]; rfl

section
variable {Ξ : Psh.{w}} (ℓ : Lines Ξ Δ) {i j : Bool} (hij : (!i) = j)

/-- Transport along the lines. -/
def along (i j : Bool) : Map (D.sub (ℓ.at i)) (D.sub (ℓ.at j)) where
  map := fun {_ x} t => tr F (γ := ℓ.map x) rfl t rfl
  nat := fun {_ _ x} f {_} h t =>
    (tr_nat F (γ := ℓ.map x) rfl t f (by rw [h, ℓ.nat]) _ rfl rfl _ rfl).symm

theorem end_pr {x : Ξ.obj K} (j : Bool) :
    (ℓ.at j).map (Ξ.res pr x) = Δ.res pr ((ℓ.at j).map x) := (ℓ.at j).nat pr x

theorem hp_of {z : (tot (D.sub (ℓ.at j))).obj K} (a : FibreEl (along F ℓ i j) z)
    {ε' : Δ.obj K} (q : ε' = Δ.res (side false id) ((ℓ.at j).map (Ξ.res pr z.1)))
    (q' : ε' = Δ.res (side j id) (ℓ.map z.1)) :
    D.res (side false id) q a.path = tr F (i := i) rfl a.el q' := by
  subst q'; exact a.left

/-- The square of a point of the fibre. -/
noncomputable def sqE {z : (tot (D.sub (ℓ.at j))).obj K} (a : FibreEl (along F ℓ i j) z) :
    D.fam (Δ.res pr (ℓ.map z.1) : Δ.obj (St.dbl (St.dbl K))) :=
  sq F hij (γ := ℓ.map z.1) rfl a.el rfl (end_pr ℓ j) a.path fun q q' => hp_of F ℓ a q q'

theorem sqE_nat {z : (tot (D.sub (ℓ.at j))).obj K} (a : FibreEl (along F ℓ i j) z) (g : L → K)
    {z' : (tot (D.sub (ℓ.at j))).obj L} (k : z' = (tot (D.sub (ℓ.at j))).res g z)
    (n : Δ.res pr (ℓ.map z'.1) = Δ.res (up (up g)) (Δ.res pr (ℓ.map z.1))) :
    D.res (up (up g)) n (sqE F ℓ hij a) = sqE F ℓ hij ((Fibre _).res g k a) := by
  have k₁ : z'.1 = Ξ.res g z.1 := congrArg Sigma.fst k
  exact sq_nat F hij (γ := ℓ.map z.1) rfl a.el rfl (end_pr ℓ j) a.path _ g
    (γ' := ℓ.map z'.1) (by rw [k₁, ℓ.nat]) rfl _ rfl (end_pr ℓ j) _ _ n

end
end Trans

end ComputationalPaths.DependentPath.Corner
