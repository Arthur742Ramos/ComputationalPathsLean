/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Inverse

/-!
# The path in the universe that a map with an inverse gives

* `Qi.ua D`: a line of types with the two types of `D` at its ends, exactly (`Qi.ua_left`,
  `Qi.ua_right`).  It is glued from the map of `D` and the identity.
* `Qi.uaE`: a section over this line from an element to its value under the map (`Qi.uaE_side`).
  So transport along the line is the map, up to a path.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

/-- The given map, or the identity of its target. -/
@[reducible] def Qi.pick (D : Qi.{u} K) (c : Bool) : Qi.{u} K where
  A := match c with | false => D.A | true => D.B
  B := D.B
  f := match c with | false => D.f | true => fun a => a
  g := match c with | false => D.g | true => fun a => a
  h := match c with | false => D.h | true => fun a => D.B.res pr a
  k := match c with | false => D.k | true => fun a => D.B.res pr a
  f_nat := match c with | false => D.f_nat | true => fun _ _ _ => rfl
  g_nat := match c with | false => D.g_nat | true => fun _ _ _ => rfl
  h_nat := match c with
    | false => D.h_nat
    | true => fun n _ a => (D.B.res_res pr (up n) a).trans (D.B.res_res n pr a).symm
  k_nat := match c with
    | false => D.k_nat
    | true => fun n _ a => (D.B.res_res pr (up n) a).trans (D.B.res_res n pr a).symm
  h0 := match c with | false => D.h0 | true => fun a => D.B.res_pr a false
  h1 := match c with | false => D.h1 | true => fun a => D.B.res_pr a true
  k0 := match c with | false => D.k0 | true => fun a => D.B.res_pr a false
  k1 := match c with | false => D.k1 | true => fun a => D.B.res_pr a true

theorem Qi.pick_sub (D : Qi.{u} K) (c : Bool) (n : L → K) : (D.sub n).pick c =
    (D.pick c).sub n := by
  cases c <;> rfl

/-- The presheaf of maps with an inverse, and a coordinate. -/
@[reducible] def EqP : Psh.{u + 1} where
  obj := fun K => Qi.{u} K × (K → Bool)
  res := fun f x => ⟨x.1.sub f, x.2 ∘ f⟩
  res_id := fun _ => rfl
  res_res := fun _ _ _ => rfl

/-- The ends of the line. -/
@[reducible] def EqE : Sub EqP.{u} where
  mem := fun {K} x => ∀ l, x.2 l = x.2 K.elt
  res := fun _ _ m _ => (m _).trans (m _).symm

/-- The target. -/
@[reducible] def eqB : Hom EqP.{u} U.{u} := ⟨fun x => x.1.B.toFT, fun f x => x.1.B.toFT_sub f⟩

/-- The types at the ends. -/
@[reducible] def eqT : Hom EqE.{u}.psh U.{u} where
  map := fun {K} x => (x.1.1.pick (x.1.2 K.elt)).A.toFT
  nat := fun {K L} f x => by
    change ((x.1.1.sub f).pick (x.1.2 (f L.elt))).A.toFT = _
    rw [x.2 (f L.elt), Qi.pick_sub]
    exact Fm.toFT_sub _ f

theorem pick_f (D : Qi.{u} K) {c c' : Bool} (e : c' = c) (f : L → K) (g : M → L)
    (a : (D.pick c).A.fam f)
    (h : ((D.sub (f ∘ g)).pick c').A.toFT = U.res g ((D.pick c).A.sub f).toFT) :
    ((D.sub (f ∘ g)).pick c').f (x := id) (El.res g h a) = D.B.res g ((D.pick c).f a) := by
  subst e; cases c' <;> exact (Qi.f_nat _ g a).symm

theorem pick_f' (D : Qi.{u} K) {c c' : Bool} (e : c' = c) (f : L → K)
    (a : ((D.sub f).pick c').A.fam id)
    (h : ((D.pick c).A.sub f).toFT = U.res id ((D.sub f).pick c').A.toFT) :
    (D.pick c).f (x := f) (El.res id h a) = ((D.sub f).pick c').f (x := id) a := by
  subst e; cases c'
  · exact congrArg D.f (D.A.res_id a)
  · exact D.B.res_id a

/-- The maps at the ends. -/
def eqw : Map (El.sub eqT.{u}) ((El.sub eqB.{u}).sub EqE.incl) where
  map := fun {K x} a => (x.1.1.pick (x.1.2 K.elt)).f (x := id) a
  nat := fun {K L x} f {z} h a => by
    subst h
    exact pick_f x.1.1 (x.2 _) id f a (eqT.nat f x)

/-! ## Contractible fibres -/

section
variable {z : (tot ((El.sub eqB.{u}).sub EqE.incl)).obj K} {χ : Sieve K} (s : Part (Fibre eqw) z χ)

theorem eqT_at (x : EqE.{u}.psh.obj K) (f : L → K) :
    ((x.1.1.pick (x.1.2 K.elt)).A.sub f).toFT = U.res id (eqT.map (EqE.psh.res f x)) :=
  (Fm.toFT_sub _ f).trans ((eqT.nat f x).symm.trans (U.res_id _).symm)

/-- The fibre problem. -/
def eqPb : Pb (z.1.1.1.pick (z.1.1.2 K.elt)) (id : K → K) where
  y := z.2
  χ := χ
  a := ⟨fun f m => El.res id (eqT_at z.1 f) (s.val f m rfl).el, fun f g m m' => by
    have E := congrArg FibreEl.el (s.res f g m m' rfl ((tot _).res_res f g z).symm rfl)
    rw [← E]
    have k : ((z.1.1.1.pick (z.1.1.2 K.elt)).A.sub (f ∘ g)).toFT =
        U.res g (eqT.map (EqE.psh.res f z.1)) :=
      (eqT_at z.1 (f ∘ g)).trans ((U.res_id _).trans (eqT.nat g (EqE.psh.res f z.1)))
    refine Eq.trans ?_ (El.res_res g id (eqT.nat g (EqE.psh.res f z.1)) _ k _).symm
    exact El.res_res id g (eqT_at z.1 f) (Fm.toFT_sub ((z.1.1.1.pick (z.1.1.2 K.elt)).A.sub f) g) k
        _⟩
  p := ⟨fun n m => z.1.1.1.B.res (gr₀ n) (s.val (pr ∘ n) m rfl).path, fun f g m m' => by
    have E := congrArg FibreEl.path (s.res (pr ∘ f) g m m' rfl
        ((tot _).res_res (pr ∘ f) g z).symm rfl)
    refine Eq.trans ?_ (congrArg (z.1.1.1.B.res (gr₀ (f ∘ g))) E)
    exact (z.1.1.1.B.res_res _ _ _).trans (z.1.1.1.B.res_res (up g) (gr₀ (f ∘ g)) _).symm⟩
  p0 := fun n m m' => by
    refine (z.1.1.1.B.res_gr _ n m').trans (Eq.trans (s.val (pr ∘ n) m rfl).left ?_)
    exact (pick_f' z.1.1.1 (z.1.2 _) (pr ∘ n) (s.val (pr ∘ n) m rfl).el (eqT_at z.1 (pr ∘ n))).symm
  p1 := fun n m m' => (z.1.1.1.B.res_gr _ n m').trans (s.val (pr ∘ n) m rfl).right

theorem eq_val {L : St} (f : L → K) (m) {δ δ' : (tot ((El.sub eqB.{u}).sub EqE.incl)).obj L}
    (h : δ = δ') (k) (k') :
    HEq (s.val f m (δ := δ) k).el (s.val f m (δ := δ') k').el ∧
      HEq (s.val f m (δ := δ) k).path (s.val f m (δ := δ') k').path := by
          subst h; exact ⟨.rfl, .rfl⟩

/-- The extension. -/
noncomputable def eqExt : FibreEl eqw z where
  el := (eqPb s).e
  path := (eqPb s).q
  left := (eqPb s).q_left
  right := (eqPb s).q_right

/-- The problem over a map. -/
def Pb.at {D : Qi.{u} K} {f : L → K} (P : Pb (D.sub f) (id : L → L)) : Pb D f :=
  ⟨P.y, P.χ, ⟨P.a.at', P.a.res⟩, ⟨P.p.at', P.p.res⟩, P.p0, P.p1⟩

theorem eq_aux (D : Qi.{u} K) {c c' : Bool} (e : c' = c) (g : L → K)
    (P : Pb (D.pick c) (id : K → K))
    (P' : Pb ((D.sub g).pick c') (id : L → L)) (hy : P'.y = D.B.res g P.y)
    (hχ : ∀ {N : St} (f : N → L), P'.χ.mem f ↔ P.χ.mem (g ∘ f))
    (ha : ∀ {N : St} (f : N → L) (m) (m'), HEq (P'.a.at' f m) (P.a.at' (g ∘ f) m'))
    (hp : ∀ {N : St} (f : N → St.dbl L) (m) (m'), P'.p.at' f m = P.p.at' (up g ∘ f) m')
    (h : ((D.sub g).pick c').A.toFT = U.res g (D.pick c).A.toFT) :
    El.res g h P.e = P'.e ∧ D.B.res (up g) P.q = P'.q := by
  subst e
  have O : ∀ (P' : Pb ((D.pick c').sub g) (id : L → L)) (hy : P'.y = D.B.res g P.y)
    (hχ : ∀ {N : St} (f : N → L), P'.χ.mem f ↔ P.χ.mem (g ∘ f))
    (ha : ∀ {N : St} (f : N → L) (m) (m'), HEq (P'.a.at' f m) (P.a.at' (g ∘ f) m'))
    (hp : ∀ {N : St} (f : N → St.dbl L) (m) (m'), P'.p.at' f m = P.p.at' (up g ∘ f) m'),
      Pb.Over P g P'.at := fun P' hy hχ ha hp => ⟨hy, hχ, fun f m m' => eq_of_heq (ha f m m'), hp⟩
  cases c'
  · exact ⟨(O P' hy hχ ha hp).e.symm, (O P' hy hχ ha hp).q.symm⟩
  · exact ⟨(O P' hy hχ ha hp).e.symm, (O P' hy hχ ha hp).q.symm⟩
end

theorem El_heq {X : U.{u}.obj K} {Y : U.{u}.obj K} (h : Y = U.res id X) (a : El.fam X) :
    HEq (El.res id h a) a := (cast_heq _ _).trans (heq_of_eq (X.ty.res_id a _))

/-- **A map with an inverse has contractible fibres.** -/
noncomputable def eqTriv : Triv (Fibre eqw.{u}) where
  ext := fun z χ s => eqExt s
  eq := fun z χ s L f m δ k => by
    subst k
    refine FibreEl.ext ?_ ?_
    · have E := (eqPb s).e_on f m
      have k : eqT.map (EqE.psh.res f z.1) = U.res id ((z.1.1.1.pick (z.1.1.2 _)).A.sub f).toFT :=
        (U.res_id _).symm.trans ((eqT_at z.1 f).symm.trans (U.res_id _).symm)
      refine Eq.trans ?_ ((congrArg (El.res id k) E).trans ?_)
      · exact (El.res_res f id (Fm.toFT_sub _ f) k (eqT.nat f z.1) (eqPb s).e).symm
      · exact (El.res_res id id (eqT_at z.1 f) k (U.res_id _).symm _).trans (El.res_id _ _)
    · have m' : ((eqPb s).χ.pull pr).mem (up f) := χ.comp pr m
      refine ((eqPb s).q_on (up f) m').trans ?_
      have E := congrArg FibreEl.path (s.res f pr m m' rfl ((tot _).res_res f pr z).symm rfl)
      refine (congrArg (z.1.1.1.B.res (gr₀ (up f))) E).symm.trans ?_
      exact (z.1.1.1.B.res_res _ _ _).trans (z.1.1.1.B.res_id _)
  nat := fun z χ s L g δ k => by
    subst k
    have A := eq_aux z.1.1.1 (z.1.2 _) g (eqPb s) (eqPb (s.pull g rfl (χ.pull g) fun _ h => h)) rfl
      (fun f => Iff.rfl) (fun f m m' => (El_heq
          (eqT_at ((tot ((El.sub eqB.{u}).sub EqE.incl)).res g z).1 f) _).trans
        ((eq_val s (g ∘ f) m' ((tot _).res_res g f z) _ _).1.trans
            (El_heq (eqT_at z.1 (g ∘ f)) _).symm))
      (fun f m m' => congrArg (z.1.1.1.B.res (gr₀ f))
        (eq_of_heq (eq_val s (g ∘ pr ∘ f) m' ((tot _).res_res g (pr ∘ f) z) _ _).2))
      (eqT.nat g z.1)
    exact FibreEl.ext A.1 A.2

/-! ## The line of types -/

/-- The aligned glued type. -/
noncomputable def eqAl :=
  GlueFib.aligned (Φ := EqE.{u}) (P := El.sub eqB) (El.fib.sub eqT) (El.fib.sub eqB) eqTriv

/-- The type at a coordinate. -/
noncomputable def uaF (x : EqP.{u}.obj K) : FT.{u} K := cl eqAl.fib x

theorem uaF_nat (f : L → K) (x : EqP.{u}.obj K) : U.res f (uaF x) = uaF (EqP.res f x) :=
  (cl_nat _ f x).symm

theorem uaF_on (x : EqE.{u}.psh.obj K) : uaF x.1 = (x.1.1.pick (x.1.2 K.elt)).A.toFT :=
  (eqAl.code x).trans ((cl_sub El.fib _ x).trans (cl_El _))

/-- **The line of types** from the source to the target. -/
noncomputable def Qi.ua (D : Qi.{u} K) : Fm.{u} (St.dbl K) :=
    (uaF (⟨D.sub pr, Prod.snd⟩ : EqP.obj _)).toFm

theorem Qi.ua_sub (D : Qi.{u} K) (f : L → K) : D.ua.sub (up f) = (D.sub f).ua :=
  (FT.toFm_sub _ _).symm.trans (congrArg FT.toFm (uaF_nat _ _))

theorem Qi.ua_side (D : Qi.{u} K) (c : Bool) : D.ua.sub (side c id) = (D.pick c).A := by
  refine (FT.toFm_sub _ _).symm.trans ((congrArg FT.toFm (uaF_nat _ _)).trans ?_)
  exact (congrArg FT.toFm (uaF_on ⟨(D, fun _ => c), fun _ => rfl⟩)).trans (Fm.toFm_toFT _)

theorem Qi.ua_left (D : Qi.{u} K) : D.ua.sub (side false id) = D.A := D.ua_side false
theorem Qi.ua_right (D : Qi.{u} K) : D.ua.sub (side true id) = D.B := D.ua_side true

/-! ## The line from an element to its value -/

/-- The preimage of the value of `a` under the picked map. -/
def Qi.pre (D : Qi.{u} K) (c : Bool) {x : L → K} (a : D.A.fam x) : (D.pick c).A.fam x :=
  match c with
  | false => a
  | true => D.f a

theorem Qi.pre_f (D : Qi.{u} K) (c : Bool) {x : L → K} (a : D.A.fam x) :
    (D.pick c).f (D.pre c a) = D.f a := by cases c <;> rfl

theorem Qi.pre_nat (D : Qi.{u} K) {c c' : Bool} (e : c' = c) (f : L → K) (g : M → L) (a : D.A.fam f)
    (h : ((D.sub (f ∘ g)).pick c').A.toFT = U.res g ((D.sub f).pick c).A.toFT) :
    El.res g h ((D.sub f).pre c (x := id) a) = (D.sub (f ∘ g)).pre c' (x := id) (D.A.res g a) := by
  subst e; cases c'
  · rfl
  · exact D.f_nat g a

/-- The glued element. -/
def eqGl (x : EqP.{u}.obj K) (a : x.1.A.fam id) : (Glue eqw).fam x :=
  .mk eqw (x.1.f a) (fun {L} f _ => (x.1.sub f).pre (x.2 (f L.elt)) (x := id) (x.1.A.res f a))
    (fun {L M} f g h h' => by
      refine (Qi.pre_nat x.1 (h _) f g (x.1.A.res f a)
        (eqT.nat g ⟨EqP.res f x, h⟩)).trans ?_
      exact congrArg ((x.1.sub (f ∘ g)).pre (x.2 (f (g M.elt))) (x := id)) (x.1.A.res_res f g a))
    fun {L} f h => ((x.1.sub f).pre_f _ _).trans (x.1.f_nat f a).symm

theorem eqGl_nat (f : L → K) (x : EqP.{u}.obj K) (a : x.1.A.fam id) :
    (Glue eqw).res f rfl (eqGl x a) = eqGl (EqP.res f x) (x.1.A.res f a) := by
  refine GlueEl.ext (x.1.f_nat f a) fun {M} g m => ?_
  refine ((eqGl x a).at'_rfl (f ∘ g) m).trans ?_
  exact congrArg ((x.1.sub (f ∘ g)).pre (x.2 (f (g M.elt))) (x := id)) (x.1.A.res_res f g a).symm

/-- The element of the line of types. -/
noncomputable def eqLn (x : EqP.{u}.obj K) (a : x.1.A.fam id) : eqAl.ty.fam x := eqAl.j x (eqGl x a)

theorem eqLn_nat (f : L → K) (x : EqP.{u}.obj K) (a : x.1.A.fam id) :
    eqAl.ty.res f rfl (eqLn x a) = eqLn (EqP.res f x) (x.1.A.res f a) :=
  congrArg (eqAl.j _) ((congrArg ((Glue eqw).res f rfl) (eqAl.ij x _)).trans (eqGl_nat f x a))

theorem eqLn_on (x : EqE.{u}.psh.obj K) (a : x.1.1.A.fam id) :
    HEq (eqLn x.1 a) (x.1.1.pre (x.1.2 K.elt) a) := by
  refine (cast_heq (Aligned.F_on x) _).symm.trans (heq_of_eq ((eqAl.p_j x _).trans ?_))
  refine ((eqGl x.1 a).at'_rfl id fun l => x.2 l).trans ?_
  exact congrArg (x.1.1.pre (x.1.2 K.elt)) (x.1.1.A.res_id a)

/-- **The section from `a` to its value.** -/
noncomputable def Qi.uaE (D : Qi.{u} K) (a : Sec D.A.toPre) : Sec D.ua.toPre where
  val := fun {L} x => eqLn (EqP.res x (⟨D.sub pr, Prod.snd⟩ : EqP.obj (St.dbl K))) (a.val (pr ∘ x))
  res := fun {L M} f x => by
    refine (eqLn_nat f (EqP.res x (⟨D.sub pr, Prod.snd⟩ : EqP.obj (St.dbl K)))
        (a.val (pr ∘ x))).trans ?_
    exact congrArg (eqLn (EqP.res (x ∘ f) (⟨D.sub pr, Prod.snd⟩ : EqP.obj (St.dbl K)))) (a.res f _)

theorem Qi.uaE_side (D : Qi.{u} K) (a : Sec D.A.toPre) (c : Bool) :
    HEq ((D.uaE a).val (side c id)) (D.pre c (a.val id)) :=
  eqLn_on ⟨(D, fun _ => c), fun _ => rfl⟩ (a.val id)

end ComputationalPaths.DependentPath.Corner
