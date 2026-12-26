/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Along

/-!
# Transport along a line is an equivalence

The fibres of `Trans.along` are trivial (`Trans.triv`): a partial point extends to a total one.
The new element is the end of a composite backwards along the line (`Trans.tE`), and the new path
is a composite of squares (`Trans.pth`).  Both extend the given ones (`Trans.tE_ext`,
`Trans.pth_ext`) and are stable under change of stage.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St} {Δ : Psh.{v}} {D : Ty.{u} Δ} (F : Fib D)
variable {Ξ : Psh.{w}} (ℓ : Trans.Lines Ξ Δ) {i j : Bool} (hij : (!i) = j)

namespace Trans

variable {x : (tot (D.sub (ℓ.at j))).obj K} {ψ : Sieve K}
variable (s : Part (Fibre (along F ℓ i j)) x ψ)

/-- The square of the given point at `f`. -/
noncomputable def sqF (f : L → K) (m : ψ.mem f) :
    D.fam (Δ.res pr (ℓ.map (Ξ.res f x.1)) : Δ.obj (St.dbl (St.dbl L))) :=
  sqE F ℓ hij (s.val f m rfl)

theorem sqF_nat (f : L → K) (m : ψ.mem f) (g : M → L) (m') (n) :
    D.res (up (up g)) n (sqF F ℓ hij s f m) = sqF F ℓ hij s (f ∘ g) m' := by
  have k : (tot (D.sub (ℓ.at j))).res (f ∘ g) x =
      (tot (D.sub (ℓ.at j))).res g ((tot (D.sub (ℓ.at j))).res f x) :=
    ((tot (D.sub (ℓ.at j))).res_res f g x).symm
  exact (sqE_nat F ℓ hij (s.val f m rfl) g k n).trans
    (congrArg (sqE F ℓ hij) (s.res f g m m' rfl k rfl))

theorem sqF_congr {f f' : L → K} (h : f = f') (m : ψ.mem f) (m') {δ : Δ.obj M}
    (g : M → St.dbl (St.dbl L)) (n n') :
    D.res g (δ := δ) n (sqF F ℓ hij s f m) = D.res g n' (sqF F ℓ hij s f' m') := by
  subst h; rfl

/-- Restrictions of the squares. -/
theorem sqF_res {f : L → K} (m : ψ.mem f) (g : N → St.dbl (St.dbl L)) {f' : M → K} (m' : ψ.mem f')
    (g' : N → St.dbl (St.dbl M)) (h : f ∘ pr ∘ pr ∘ g = f' ∘ pr ∘ pr ∘ g')
    (h₁ : ∀ l, (g l).1.2 = (g' l).1.2) (h₂ : ∀ l, (g l).2 = (g' l).2) {δ : Δ.obj N} (n n') :
    D.res g (δ := δ) n (sqF F ℓ hij s f m) = D.res g' n' (sqF F ℓ hij s f' m') := by
  let c : N → St.dbl (St.dbl N) := fun l => ((l, (g l).1.2), (g l).2)
  have e₀ : g = up (up (pr ∘ pr ∘ g)) ∘ c := rfl
  have e₁ : g' = up (up (pr ∘ pr ∘ g')) ∘ c :=
    funext fun l => Prod.ext (Prod.ext rfl (h₁ l).symm) (h₂ l).symm
  have m₀ : ψ.mem (f ∘ pr ∘ pr ∘ g) := ψ.comp _ m
  have m₁ : ψ.mem (f' ∘ pr ∘ pr ∘ g') := ψ.comp _ m'
  have q₀ : Δ.res pr (ℓ.map (Ξ.res (f ∘ pr ∘ pr ∘ g) x.1)) =
      Δ.res (up (up (pr ∘ pr ∘ g))) (Δ.res pr (ℓ.map (Ξ.res f x.1))) := by
    rw [← Ξ.res_res, ℓ.nat]; simp only [Δ.res_res]; rfl
  have q₁ : Δ.res pr (ℓ.map (Ξ.res (f' ∘ pr ∘ pr ∘ g') x.1)) =
      Δ.res (up (up (pr ∘ pr ∘ g'))) (Δ.res pr (ℓ.map (Ξ.res f' x.1))) := by
    rw [← Ξ.res_res, ℓ.nat]; simp only [Δ.res_res]; rfl
  have n₀ : δ = Δ.res c (Δ.res pr (ℓ.map (Ξ.res (f ∘ pr ∘ pr ∘ g) x.1))) := by
    rw [q₀, Δ.res_res]; exact n
  have n₁ : δ = Δ.res c (Δ.res pr (ℓ.map (Ξ.res (f' ∘ pr ∘ pr ∘ g') x.1))) := by
    rw [q₁, Δ.res_res]; exact n'.trans (congrArg (Δ.res · _) e₁)
  have a := (D.res_res (up (up (pr ∘ pr ∘ g))) c q₀ n₀ n (sqF F ℓ hij s f m)).symm
  have b := (D.res_res (up (up (pr ∘ pr ∘ g'))) c q₁ n₁ (n'.trans (congrArg (Δ.res · _) e₁))
    (sqF F ℓ hij s f' m')).symm
  rw [sqF_nat F ℓ hij s f m _ m₀] at a
  rw [sqF_nat F ℓ hij s f' m' _ m₁] at b
  exact a.trans ((sqF_congr F ℓ hij s h m₀ m₁ c n₀ n₁).trans (b.symm.trans
    (D.res_congr e₁.symm _ _ _)))

/-- The square at `(∙, j)` is the path. -/
theorem sqF_path (f : L → K) (m : ψ.mem f) (g : M → St.dbl (St.dbl L))
    (m' : ((Sieve.at j).pull pr).mem g) {δ : Δ.obj M} (n n') :
    D.res g (δ := δ) n (sqF F ℓ hij s f m) = D.res (nu ∘ g) n' (s.val f m rfl).path :=
  sq_path F hij (γ := ℓ.map (Ξ.res f x.1)) rfl (s.val f m rfl).el rfl (end_pr ℓ j)
    (s.val f m rfl).path (fun q q' => hp_of F ℓ (s.val f m rfl) q q') g m' n n'

/-- The square at `(∙, i)` is constant. -/
theorem sqF_el (f : L → K) (m : ψ.mem f) (g : M → St.dbl (St.dbl L))
    (m' : ((Sieve.at i).pull pr).mem g) {δ : Δ.obj M} (n n') :
    D.res g (δ := δ) n (sqF F ℓ hij s f m) = D.res (pr ∘ pr ∘ g) n' (s.val f m rfl).el := by
  have q : δ = Δ.res (pr ∘ g) (ℓ.map (Ξ.res f x.1)) := Δ.join pr g n
  exact (sq_lift F hij (γ := ℓ.map (Ξ.res f x.1)) rfl (s.val f m rfl).el rfl (end_pr ℓ j)
    (s.val f m rfl).path (fun q q' => hp_of F ℓ (s.val f m rfl) q q') g (.inl m') n q).trans
    (lift_side F _ _ (pr ∘ g) m' q n')

/-- The square at `(∙, false)` is the lift. -/
theorem sqF_lift (f : L → K) (m : ψ.mem f) (g : M → St.dbl (St.dbl L))
    (m' : (Sieve.at false).mem g) {δ : Δ.obj M} (n n') :
    D.res g (δ := δ) n (sqF F ℓ hij s f m) = D.res (pr ∘ g) n'
      (lift F (γ := ℓ.map (Ξ.res f x.1)) rfl (s.val f m rfl).el) :=
  sq_lift F hij (γ := ℓ.map (Ξ.res f x.1)) rfl (s.val f m rfl).el rfl (end_pr ℓ j)
    (s.val f m rfl).path (fun q q' => hp_of F ℓ (s.val f m rfl) q q') g (.inr m') n n'

/-! ### The total lift -/

/-- The graph of the last coordinate, at the end of the path. -/
def gt (g : L → St.dbl K) : L → St.dbl (St.dbl L) := fun l => ((l, (g l).2), true)

theorem gt_ix (g : L → St.dbl K) {δ : Δ.obj L} (n : δ = Δ.res g (ℓ.map x.1)) :
    δ = Δ.res (gt g) (Δ.res pr (ℓ.map (Ξ.res (pr ∘ g) x.1))) := by
  rw [n, ℓ.nat]; simp only [Δ.res_res]; rfl

/-- The given lifts. -/
noncomputable def tA : Part D (ℓ.map x.1) (ψ.pull pr) where
  val := fun g m _ n => D.res (gt g) (gt_ix ℓ g n) (sqF F ℓ hij s (pr ∘ g) m)
  res := fun g g' m m' _ _ a b c =>
    (D.res_res (gt g) g' _ _ (Δ.join (gt g) g' (by rw [b]; exact congrArg _ (gt_ix ℓ g a))) _).trans
      (sqF_res F ℓ hij s m _ m' _ rfl (fun _ => rfl) (fun _ => rfl) _ _)

theorem side_ix (g : L → St.dbl K) (m : (Sieve.at j).mem g) {δ : Δ.obj L}
    (n : δ = Δ.res g (ℓ.map x.1)) : δ = Δ.res (pr ∘ g) ((ℓ.at j).map x.1) := by
  rw [n, Δ.res_res]; exact congrArg (Δ.res · _) (side_of m)

/-- The given end. -/
def tB : Part D (ℓ.map x.1) (.at j) where
  val := fun g m _ n => D.res (pr ∘ g) (side_ix ℓ g m n) x.2
  res := fun g g' _ _ _ _ _ _ _ => D.res_res (pr ∘ g) g' _ _ _ x.2

theorem t_agree (g : L → St.dbl K) (m : (ψ.pull pr).mem g) (m' : (Sieve.at j).mem g) :
    (tA F ℓ hij s).val g m rfl = (tB ℓ (x := x)).val g m' rfl := by
  have q : Δ.res g (ℓ.map x.1) = Δ.res (nu ∘ gt g)
      ((ℓ.at j).map (Ξ.res pr (Ξ.res (pr ∘ g) x.1))) := by
    rw [(ℓ.at j).nat, (ℓ.at j).nat, side_ix ℓ g m' rfl]; simp only [Δ.res_res]; rfl
  refine (sqF_path F ℓ hij s (pr ∘ g) m (gt g) m' _ q).trans ?_
  have R := (s.val (pr ∘ g) m rfl).right
  have q₁ : Δ.res g (ℓ.map x.1) = Δ.res id ((ℓ.at j).map (Ξ.res (pr ∘ g) x.1)) := by
    rw [(ℓ.at j).nat, Δ.res_id]; exact side_ix ℓ g m' rfl
  have R' := congrArg (D.res id q₁) R
  exact (D.res_res (side true id) id _ _ q _).symm.trans
    (R'.trans (D.res_res (pr ∘ g) id _ _ (side_ix ℓ g m' rfl) x.2))

/-- The total lift. -/
noncomputable def tL : D.fam (ℓ.map x.1) :=
  F.fill _ ψ j ((tA F ℓ hij s).or (tB ℓ) (t_agree F ℓ hij s))

theorem tL_left (g : L → St.dbl K) (m : (ψ.pull pr).mem g) {δ : Δ.obj L} (n) (n') :
    D.res g (δ := δ) n (tL F ℓ hij s) = D.res (gt g) n' (sqF F ℓ hij s (pr ∘ g) m) := by
  have m' : (ψ.box j).mem g := Or.inl m
  exact (F.fill_ext _ _ _ _ g m' n).trans (Part.or_left _ _ (t_agree F ℓ hij s) g m _ n)

theorem tL_right (g : L → St.dbl K) (m : (Sieve.at j).mem g) {δ : Δ.obj L} (n) (n') :
    D.res g (δ := δ) n (tL F ℓ hij s) = D.res (pr ∘ g) n' x.2 := by
  have m' : (ψ.box j).mem g := Or.inr m
  exact (F.fill_ext _ _ _ _ g m' n).trans (Part.or_right _ _ (t_agree F ℓ hij s) g m _ n)

/-- The new element. -/
noncomputable def tE : D.fam ((ℓ.at i).map x.1) := D.res (side i id) rfl (tL F ℓ hij s)

theorem tE_ext (f : L → K) (m : ψ.mem f) (n) :
    D.res f n (tE F ℓ hij s) = (s.val f m rfl).el := by
  have q : (ℓ.at i).map (Ξ.res f x.1) = Δ.res (side i f) (ℓ.map x.1) := by
    rw [(ℓ.at i).nat, Δ.res_res]; rfl
  refine (D.res_res (side i id) f _ _ q _).trans ((tL_left F ℓ hij s (side i f) m q
    (gt_ix ℓ (side i f) q)).trans ?_)
  refine (sqF_el F ℓ hij s f m (gt (side i f)) (fun _ => rfl) _ (Δ.res_id _).symm).trans ?_
  exact D.res_id _ _

theorem sqE_congr {z z' : (tot (D.sub (ℓ.at j))).obj M} (e : z = z')
    (a : FibreEl (along F ℓ i j) z) (a' : FibreEl (along F ℓ i j) z')
    (h : (Fibre (along F ℓ i j)).res id (e.trans ((tot _).res_id _).symm) a' = a)
    (c : N → St.dbl (St.dbl M)) {δ : Δ.obj N} (n n') :
    D.res c (δ := δ) n (sqE F ℓ hij a) = D.res c n' (sqE F ℓ hij a') := by
  subst e
  obtain rfl : a' = a := ((Fibre (along F ℓ i j)).res_id a' _).symm.trans h
  rfl

theorem sqF_pull (g : L → K) {x' : (tot (D.sub (ℓ.at j))).obj L}
    (k : x' = (tot (D.sub (ℓ.at j))).res g x) (f : M → L) (m : ψ.mem (g ∘ f))
    (c : N → St.dbl (St.dbl M)) {δ : Δ.obj N} (n n') :
    D.res c (δ := δ) n (sqF F ℓ hij (s.pull g k (ψ.pull g) fun _ h => h) f m) =
      D.res c n' (sqF F ℓ hij s (g ∘ f) m) := by
  have e : (tot (D.sub (ℓ.at j))).res f x' = (tot (D.sub (ℓ.at j))).res (g ∘ f) x := by
    rw [k, (tot (D.sub (ℓ.at j))).res_res]
  exact sqE_congr F ℓ hij e _ _ (s.res (g ∘ f) id m m rfl _ _) c n n'

theorem fst_eq {g : L → K} {x' : (tot (D.sub (ℓ.at j))).obj L}
    (k : x' = (tot (D.sub (ℓ.at j))).res g x) : x'.1 = Ξ.res g x.1 := congrArg Sigma.fst k

theorem tL_nat (g : L → K) {x' : (tot (D.sub (ℓ.at j))).obj L}
    (k : x' = (tot (D.sub (ℓ.at j))).res g x) (q : ℓ.map x'.1 = Δ.res (up g) (ℓ.map x.1)) :
    D.res (up g) q (tL F ℓ hij s) = tL F ℓ hij (s.pull g k (ψ.pull g) fun _ h => h) := by
  refine F.fill_nat _ _ _ _ g q (fun _ => Iff.rfl) fun {M} f i₁ j₁ δ₁ a b => ?_
  by_cases m : (ψ.pull (g ∘ pr)).mem f
  · have m' : (ψ.pull pr).mem (up g ∘ f) := m
    refine (Part.or_left _ _ (t_agree F ℓ hij _) f m (.inl m) a).trans
      (Eq.trans ?_ (Part.or_left _ _ (t_agree F ℓ hij s) (up g ∘ f) m' (.inl m') b).symm)
    exact sqF_pull F ℓ hij s g k (pr ∘ f) m (gt f) _ (gt_ix ℓ (up g ∘ f) b)
  · have m₁ : (Sieve.at j).mem f := i₁.resolve_left m
    have m₂ : (Sieve.at j).mem (up g ∘ f) := m₁
    refine (Part.or_right _ _ (t_agree F ℓ hij _) f m₁ (.inr m₁) a).trans
      (Eq.trans ?_ (Part.or_right _ _ (t_agree F ℓ hij s) (up g ∘ f) m₂ (.inr m₂) b).symm)
    have E : (D.sub (ℓ.at j)).res g (fst_eq ℓ k) x.2 = x'.2 := by subst k; rfl
    exact (congrArg (D.res (pr ∘ f) _) E.symm).trans (D.res_res g (pr ∘ f) _ _ _ x.2)

theorem tE_nat (g : L → K) {x' : (tot (D.sub (ℓ.at j))).obj L}
    (k : x' = (tot (D.sub (ℓ.at j))).res g x) (q) :
    D.res g q (tE F ℓ hij s) = tE F ℓ hij (s.pull g k (ψ.pull g) fun _ h => h) := by
  have e : ℓ.map x'.1 = Δ.res (up g) (ℓ.map x.1) := by rw [fst_eq ℓ k, ℓ.nat]
  have q' : (ℓ.at i).map x'.1 = Δ.res (side i g) (ℓ.map x.1) := by
    rw [q, Δ.res_res]; rfl
  exact (D.res_res (side i id) g _ _ q' _).trans ((D.res_res (up g) (side i id) _ _ q' _).symm.trans
    (congrArg (D.res (side i id) rfl) (tL_nat F ℓ hij s g k e)))

/-! ### The path -/

/-- The value at `(∙, false)`. -/
noncomputable def pA : Part D (Δ.res nu (ℓ.map x.1)) ((Sieve.at false).pull pr) where
  val := fun g _ _ n => D.res (nu ∘ g) (Δ.join nu g n) (lift F (γ := ℓ.map x.1) rfl (tE F ℓ hij s))
  res := fun g g' _ _ _ _ _ _ _ => D.res_res (nu ∘ g) g' _ _ _ _

/-- The value at `(∙, true)`. -/
noncomputable def pB : Part D (Δ.res nu (ℓ.map x.1)) ((Sieve.at true).pull pr) where
  val := fun g _ _ n => D.res (nu ∘ g) (Δ.join nu g n) (tL F ℓ hij s)
  res := fun g g' _ _ _ _ _ _ _ => D.res_res (nu ∘ g) g' _ _ _ _

/-- Exchange of the last two coordinates. -/
def ex (g : L → St.dbl (St.dbl K)) : L → St.dbl (St.dbl L) := fun l => ((l, (g l).2), (g l).1.2)

theorem ex_ix (g : L → St.dbl (St.dbl K)) {δ : Δ.obj L} (n : δ = Δ.res g (Δ.res nu (ℓ.map x.1))) :
    δ = Δ.res (ex g) (Δ.res pr (ℓ.map (Ξ.res (pr ∘ pr ∘ g) x.1))) := by
  rw [n, ℓ.nat]; simp only [Δ.res_res]; rfl

/-- The given paths. -/
noncomputable def pC : Part D (Δ.res nu (ℓ.map x.1)) ((ψ.pull pr).pull pr) where
  val := fun g m _ n => D.res (ex g) (ex_ix ℓ g n) (sqF F ℓ hij s (pr ∘ pr ∘ g) m)
  res := fun g g' m m' _ _ a b c =>
    (D.res_res (ex g) g' _ _ (Δ.join (ex g) g' (by rw [b]; exact congrArg _ (ex_ix ℓ g a))) _).trans
      (sqF_res F ℓ hij s m _ m' _ rfl (fun _ => rfl) (fun _ => rfl) _ _)

theorem st_ix (g : L → St.dbl (St.dbl K)) (m : (Sieve.at i).mem g) {δ : Δ.obj L}
    (n : δ = Δ.res g (Δ.res nu (ℓ.map x.1))) : δ = Δ.res (pr ∘ pr ∘ g) ((ℓ.at i).map x.1) := by
  rw [n, Δ.res_res, Δ.res_res]
  exact congrArg (Δ.res · _) (side_of (g := nu ∘ g) m)

/-- The start. -/
noncomputable def pS : Part D (Δ.res nu (ℓ.map x.1)) (.at i) where
  val := fun g m _ n => D.res (pr ∘ pr ∘ g) (st_ix ℓ g m n) (tE F ℓ hij s)
  res := fun g g' _ _ _ _ _ _ _ => D.res_res (pr ∘ pr ∘ g) g' _ _ _ _

theorem p_CS (g : L → St.dbl (St.dbl K)) (m : ((ψ.pull pr).pull pr).mem g)
    (m' : (Sieve.at i).mem g) :
    (pC F ℓ hij s).val g m rfl = (pS F ℓ hij s).val g m' rfl := by
  have q : Δ.res g (Δ.res nu (ℓ.map x.1)) =
      Δ.res id ((ℓ.at i).map (Ξ.res (pr ∘ pr ∘ g) x.1)) := by
    rw [(ℓ.at i).nat, Δ.res_id]; exact st_ix ℓ g m' rfl
  refine (sqF_el F ℓ hij s (pr ∘ pr ∘ g) m (ex g) m' _ q).trans ?_
  exact (congrArg (D.res id q) (tE_ext F ℓ hij s (pr ∘ pr ∘ g) m ((ℓ.at i).nat _ _)).symm).trans
    (D.res_res (pr ∘ pr ∘ g) id _ _ _ _)

/-- The last two parts. -/
noncomputable def pCS := (pC F ℓ hij s).or (pS F ℓ hij s) (p_CS F ℓ hij s)

theorem p_BC (g : L → St.dbl (St.dbl K)) (m : ((Sieve.at true).pull pr).mem g)
    (m' : (((ψ.pull pr).pull pr).or (.at i)).mem g) :
    (pB F ℓ hij s).val g m rfl = (pCS F ℓ hij s).val g m' rfl := by
  by_cases c : ((ψ.pull pr).pull pr).mem g
  · refine Eq.trans ?_ (Part.or_left _ _ (p_CS F ℓ hij s) g c m' rfl).symm
    refine (tL_left F ℓ hij s (nu ∘ g) c _ (gt_ix ℓ _ (Δ.res_res ..))).trans ?_
    have h : gt (nu ∘ g) = ex g := funext fun l =>
      Prod.ext (x := gt (nu ∘ g) l) (y := ex g l) rfl (m l).symm
    exact D.res_congr h _ _ _
  · have d := m'.resolve_left c
    refine Eq.trans ?_ (Part.or_right _ _ (p_CS F ℓ hij s) g d m' rfl).symm
    have q : Δ.res g (Δ.res nu (ℓ.map x.1)) = Δ.res (side i (pr ∘ pr ∘ g)) (ℓ.map x.1) := by
      rw [Δ.res_res]; exact congrArg (Δ.res · _) (side_of (g := nu ∘ g) d)
    exact (D.res_congr (side_of (g := nu ∘ g) d) _ q _).trans
      (D.res_res (side i id) (pr ∘ pr ∘ g) _ _ _ _).symm

/-- The last three parts. -/
noncomputable def pBCS := (pB F ℓ hij s).or (pCS F ℓ hij s) (p_BC F ℓ hij s)

theorem p_AB (g : L → St.dbl (St.dbl K)) (m : ((Sieve.at false).pull pr).mem g)
    (m' : (((Sieve.at true).pull pr).or (((ψ.pull pr).pull pr).or (.at i))).mem g) :
    (pA F ℓ hij s).val g m rfl = (pBCS F ℓ hij s).val g m' rfl := by
  by_cases b : ((Sieve.at true).pull pr).mem g
  · exact absurd ((m L.elt).symm.trans (b L.elt)) Bool.false_ne_true
  have m₁ := m'.resolve_left b
  refine Eq.trans ?_ (Part.or_right _ _ (p_BC F ℓ hij s) g m₁ m' rfl).symm
  by_cases c : ((ψ.pull pr).pull pr).mem g
  · refine Eq.trans ?_ (Part.or_left _ _ (p_CS F ℓ hij s) g c m₁ rfl).symm
    let f := pr ∘ pr ∘ g
    let r : L → St.dbl L := fun l => (l, (g l).2)
    have q : Δ.res g (Δ.res nu (ℓ.map x.1)) = Δ.res r (ℓ.map (Ξ.res f x.1)) := by
      rw [ℓ.nat]; simp only [Δ.res_res]; rfl
    refine Eq.trans ?_ (sqF_lift F ℓ hij s f c (ex g) m _ q).symm
    refine Eq.trans ?_ (congrArg (D.res r q) ((lift_nat F (γ := ℓ.map x.1) (i := i) rfl
      (tE F ℓ hij s) f (ℓ.nat f x.1) ((ℓ.at i).nat _ _) rfl).trans
      (congrArg (lift F rfl) (tE_ext F ℓ hij s f c _))))
    exact (D.res_res (up f) r _ _ _ _).symm
  · have d := m₁.resolve_left c
    refine Eq.trans ?_ (Part.or_right _ _ (p_CS F ℓ hij s) g d m₁ rfl).symm
    exact lift_side F _ _ (nu ∘ g) d _ _

/-- All parts. -/
noncomputable def pAll := (pA F ℓ hij s).or (pBCS F ℓ hij s) (p_AB F ℓ hij s)

/-- Where the path is given. -/
def chi (ψ : Sieve K) : Sieve (St.dbl K) := ((Sieve.at false).or (.at true)).or (ψ.pull pr)

theorem chi_mem {ψ : Sieve K} {i : Bool} {g : L → St.dbl (St.dbl K)} (m : ((chi ψ).box i).mem g) :
    (((Sieve.at false).pull pr).or (((Sieve.at true).pull pr).or
      (((ψ.pull pr).pull pr).or (.at i)))).mem g := by
  rcases m with ((m | m) | m) | m
  · exact Or.inl m
  · exact Or.inr (Or.inl m)
  · exact Or.inr (Or.inr (Or.inl m))
  · exact Or.inr (Or.inr (Or.inr m))

/-- All parts, on a box. -/
noncomputable def pBox : Part D (Δ.res nu (ℓ.map x.1)) ((chi ψ).box i) :=
  (pAll F ℓ hij s).pull id (Δ.res_id _).symm _ fun _ => chi_mem

theorem pBox_A (g : L → St.dbl (St.dbl K)) (m : ((Sieve.at false).pull pr).mem g) (m') {δ : Δ.obj L}
    (n : δ = Δ.res g (Δ.res nu (ℓ.map x.1))) :
    (pBox F ℓ hij s).val g m' n = (pA F ℓ hij s).val g m n :=
  Part.or_left _ _ (p_AB F ℓ hij s) g m (chi_mem m') n

theorem pBox_B (g : L → St.dbl (St.dbl K)) (m : ((Sieve.at true).pull pr).mem g) (m') {δ : Δ.obj L}
    (n : δ = Δ.res g (Δ.res nu (ℓ.map x.1))) :
    (pBox F ℓ hij s).val g m' n = (pB F ℓ hij s).val g m n := by
  have a : (((Sieve.at true).pull pr).or (((ψ.pull pr).pull pr).or (.at i))).mem g := Or.inl m
  exact (Part.or_right _ _ (p_AB F ℓ hij s) g a (chi_mem m') n).trans
    (Part.or_left _ _ (p_BC F ℓ hij s) g m a n)

theorem pBox_C (g : L → St.dbl (St.dbl K)) (m : ((ψ.pull pr).pull pr).mem g) (m') {δ : Δ.obj L}
    (n : δ = Δ.res g (Δ.res nu (ℓ.map x.1))) :
    (pBox F ℓ hij s).val g m' n = (pC F ℓ hij s).val g m n := by
  have b : (((ψ.pull pr).pull pr).or (.at i)).mem g := Or.inl m
  have a : (((Sieve.at true).pull pr).or (((ψ.pull pr).pull pr).or (.at i))).mem g := Or.inr b
  exact (Part.or_right _ _ (p_AB F ℓ hij s) g a (chi_mem m') n).trans
    ((Part.or_right _ _ (p_BC F ℓ hij s) g b a n).trans
      (Part.or_left _ _ (p_CS F ℓ hij s) g m b n))

theorem pBox_S (g : L → St.dbl (St.dbl K)) (m : (Sieve.at i).mem g) (m') {δ : Δ.obj L}
    (n : δ = Δ.res g (Δ.res nu (ℓ.map x.1))) :
    (pBox F ℓ hij s).val g m' n = (pS F ℓ hij s).val g m n := by
  have b : (((ψ.pull pr).pull pr).or (.at i)).mem g := Or.inr m
  have a : (((Sieve.at true).pull pr).or (((ψ.pull pr).pull pr).or (.at i))).mem g := Or.inr b
  exact (Part.or_right _ _ (p_AB F ℓ hij s) g a (chi_mem m') n).trans
    ((Part.or_right _ _ (p_BC F ℓ hij s) g b a n).trans
      (Part.or_right _ _ (p_CS F ℓ hij s) g m b n))

include hij in
theorem path_ix (y : Ξ.obj K) : (ℓ.at j).map (Ξ.res pr y) =
    Δ.res (side (!i) id) (Δ.res nu (ℓ.map y)) := by
  subst hij; rw [(ℓ.at _).nat]; simp only [Δ.res_res]; rfl

/-- The new path. -/
noncomputable def pth : D.fam ((ℓ.at j).map (Ξ.res pr x.1)) :=
  F.comp _ (chi ψ) i (pBox F ℓ hij s) (path_ix ℓ hij x.1)

theorem pth_at (f : L → St.dbl K) (m : (chi ψ).mem f) {δ : Δ.obj L} (n) (n') :
    D.res f (δ := δ) n (pth F ℓ hij s) = (pBox F ℓ hij s).val (side (!i) f) (.inl m) n' :=
  F.ext _ _ _ _ _ f m n n'

theorem pth_nat (g : L → K) {x' : (tot (D.sub (ℓ.at j))).obj L}
    (k : x' = (tot (D.sub (ℓ.at j))).res g x) (q) :
    D.res (up g) q (pth F ℓ hij s) = pth F ℓ hij (s.pull g k (ψ.pull g) fun _ h => h) := by
  have e : ℓ.map x'.1 = Δ.res (up g) (ℓ.map x.1) := by rw [fst_eq ℓ k, ℓ.nat]
  have qE : (ℓ.at i).map x'.1 = Δ.res g ((ℓ.at i).map x.1) := by rw [fst_eq ℓ k, (ℓ.at i).nat]
  refine F.nat' _ (up g) (by rw [e]; simp only [Δ.res_res]; rfl) q _ (fun _ => Iff.rfl)
    fun {M} f i₁ j₁ η a b => ?_
  rcases i₁ with ((m | m) | m) | m
  · refine (pBox_A F ℓ hij _ f m _ a).trans (Eq.trans ?_
      (pBox_A F ℓ hij s (up (up g) ∘ f) m _ b).symm)
    change D.res (nu ∘ f) _ _ = D.res (nu ∘ up (up g) ∘ f) _ _
    rw [← tE_nat F ℓ hij s g k qE, ← lift_nat F (γ := ℓ.map x.1) rfl (tE F ℓ hij s) g e qE rfl]
    exact D.res_res (up g) (nu ∘ f) _ _ _ _
  · refine (pBox_B F ℓ hij _ f m _ a).trans (Eq.trans ?_
      (pBox_B F ℓ hij s (up (up g) ∘ f) m _ b).symm)
    change D.res (nu ∘ f) _ _ = D.res (nu ∘ up (up g) ∘ f) _ _
    rw [← tL_nat F ℓ hij s g k e]
    exact D.res_res (up g) (nu ∘ f) _ _ _ _
  · refine (pBox_C F ℓ hij _ f m _ a).trans (Eq.trans ?_
      (pBox_C F ℓ hij s (up (up g) ∘ f) m _ b).symm)
    exact sqF_pull F ℓ hij s g k (pr ∘ pr ∘ f) m (ex f) _ (ex_ix ℓ (up (up g) ∘ f) b)
  · refine (pBox_S F ℓ hij _ f m _ a).trans (Eq.trans ?_
      (pBox_S F ℓ hij s (up (up g) ∘ f) m _ b).symm)
    change D.res (pr ∘ pr ∘ f) _ _ = D.res (g ∘ pr ∘ pr ∘ f) _ _
    rw [← tE_nat F ℓ hij s g k qE]
    exact D.res_res g (pr ∘ pr ∘ f) _ _ _ _

theorem pth_left (n : (ℓ.at j).map x.1 = Δ.res (side false id) ((ℓ.at j).map (Ξ.res pr x.1))) :
    D.res (side false id) n (pth F ℓ hij s) = tr F (γ := ℓ.map x.1) rfl (tE F ℓ hij s) rfl := by
  have m : (chi ψ).mem (side (K := K) false id) := Or.inl (Or.inl fun _ => rfl)
  have n' : (ℓ.at j).map x.1 =
      Δ.res (side (!i) (side false id)) (Δ.res nu (ℓ.map x.1)) := by
    subst hij; rw [Δ.res_res]; rfl
  refine (pth_at F ℓ hij s _ m n n').trans ((pBox_A F ℓ hij s _ (fun _ => rfl) _ n').trans ?_)
  exact D.res_congr (by subst hij; rfl) _ _ _

theorem pth_right (n : (ℓ.at j).map x.1 = Δ.res (side true id) ((ℓ.at j).map (Ξ.res pr x.1))) :
    D.res (side true id) n (pth F ℓ hij s) = x.2 := by
  have m : (chi ψ).mem (side (K := K) true id) := Or.inl (Or.inr fun _ => rfl)
  have n' : (ℓ.at j).map x.1 =
      Δ.res (side (!i) (side true id)) (Δ.res nu (ℓ.map x.1)) := by
    subst hij; rw [Δ.res_res]; rfl
  refine (pth_at F ℓ hij s _ m n n').trans ((pBox_B F ℓ hij s _ (fun _ => rfl) _ n').trans ?_)
  have q : (ℓ.at j).map x.1 = Δ.res id ((ℓ.at j).map x.1) := (Δ.res_id _).symm
  exact (tL_right F ℓ hij s _ (fun _ => hij) _ q).trans (D.res_id _ _)

theorem pth_ext (f : L → K) (m : ψ.mem f) (n) :
    D.res (up f) n (pth F ℓ hij s) = (s.val f m rfl).path := by
  have m₁ : ψ.mem (f ∘ pr) := ψ.comp pr m
  have m' : (chi ψ).mem (up f) := Or.inr m₁
  have n' : (ℓ.at j).map (Ξ.res pr (Ξ.res f x.1)) =
      Δ.res (side (!i) (up f)) (Δ.res nu (ℓ.map x.1)) := by
    subst hij; rw [(ℓ.at _).nat, (ℓ.at _).nat]; simp only [Δ.res_res]; rfl
  refine (pth_at F ℓ hij s _ m' n n').trans ((pBox_C F ℓ hij s (side (!i) (up f)) m₁
      (.inl m') n').trans ?_)
  let c : St.dbl L → St.dbl (St.dbl L) := fun l => ((l.1, j), l.2)
  have q : (ℓ.at j).map (Ξ.res pr (Ξ.res f x.1)) =
      Δ.res c (Δ.res pr (ℓ.map (Ξ.res f x.1))) := by
    rw [(ℓ.at j).nat]; simp only [Δ.res_res]; rfl
  refine (sqF_res F ℓ hij s (f := f ∘ pr) m₁ (ex (side (!i) (up f))) (f' := f) m c rfl
    (fun _ => hij) (fun _ => rfl) (ex_ix ℓ (side (!i) (up f)) n') q).trans ?_
  exact (sqF_path F ℓ hij s f m c (fun _ => rfl) q (Δ.res_id _).symm).trans (D.res_id _ _)

/-- The new point of the fibre. -/
noncomputable def pnt : FibreEl (along F ℓ i j) x where
  el := tE F ℓ hij s
  path := pth F ℓ hij s
  left := pth_left F ℓ hij s _
  right := pth_right F ℓ hij s _

/-- Transport along a line is an equivalence. -/
noncomputable def triv : Triv (Fibre (along F ℓ i j)) where
  ext := fun x ψ s => pnt F ℓ hij s
  eq := fun {_} x ψ s {L} f m {δ} k => by
    subst k
    exact FibreEl.ext (tE_ext F ℓ hij s f m _) (pth_ext F ℓ hij s f m _)
  nat := fun {_} x ψ s {L} g {δ} k =>
    FibreEl.ext (tE_nat F ℓ hij s g k _) (pth_nat F ℓ hij s g k _)

end Trans

end ComputationalPaths.DependentPath.Corner
