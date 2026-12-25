/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Sheaves on a site and adjunctions, with path-valued laws

Categories, functors, presheaves and adjunctions whose equations are given by computational
paths.  This is ordinary (1-)category theory: the file is called `HigherToposPaths` for
historical reasons only.

What is proved:

- Grothendieck topologies in the sieve form of Mac Lane and Moerdijk: the maximal sieve
  covers, covers are stable under pullback, and covering is local (`HTGTop`).  From these,
  sieves larger than a cover and intersections of two covers are covers (`HTGTop.cov_of_le`,
  `HTGTop.cov_inter`).
- Sheaves as presheaves with unique amalgamation of matching families (`HTSheafCond`).  Every
  presheaf is a sheaf for the trivial topology (`trivialSheaf`).
- An example on the category of types, where a sieve covers when its maps are jointly
  surjective (`surjTop`): every representable presheaf is a sheaf (`homSheaf`), and the
  constant presheaf `Bool` is not (`constBoolPsh_not_sheaf`).  The families that contain the
  identity or a map from a nonempty type are not a topology, because they are not stable under
  pullback (`no_top_of_nonempty`).
- The Yoneda lemma: `yoneda_fwd` and `yoneda_bwd` are inverse to each other on sections and
  on the components of morphisms.  The naturality path that a morphism stores need not come
  back.
- Right adjoints preserve terminal objects (`HTAdj.mapTerminal`), so `constBool` has no left
  adjoint, while exponentials have one (`expAdj`).
- Any presheaf with the characteristic properties of the plus construction identifies two
  sections of `F` exactly when they agree on a cover (`HTPlusConstr.eta_eq_iff`).  A sheaf has
  one, itself (`HTSheafCond.plus`), and so does the constant presheaf `Bool`, which is not a
  sheaf (`constBoolPlus`).

Not here: sheafification, topoi, stacks or anything about ∞-categories.

## References

- Mac Lane & Moerdijk, *Sheaves in Geometry and Logic*, Chapter III
- de Queiroz et al., *Propositional equality, identity types, and direct
  computational paths*
-/

namespace ComputationalPaths
namespace Path
namespace HigherToposPaths

open Path

universe u v

/-! ## Path-based category infrastructure -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category with path-valued laws.  Composition is written in diagram order:
`comp f g` is `f` followed by `g`. -/
structure HTCat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom A B → Hom B C → Hom A C
  assoc : {A B C D : Obj} → (f : Hom A B) → (g : Hom B C) → (h : Hom C D) →
    Path (comp (comp f g) h) (comp f (comp g h))
  id_left : {A B : Obj} → (f : Hom A B) → Path (comp (id A) f) f
  id_right : {A B : Obj} → (f : Hom A B) → Path (comp f (id B)) f

variable {C : HTCat.{u, v}}

/-- A functor. -/
structure HTFun (C D : HTCat.{u, v}) where
  obj : C.Obj → D.Obj
  map : {A B : C.Obj} → C.Hom A B → D.Hom (obj A) (obj B)
  map_id : (A : C.Obj) → Path (map (C.id A)) (D.id (obj A))
  map_comp : {A B E : C.Obj} → (f : C.Hom A B) → (g : C.Hom B E) →
    Path (map (C.comp f g)) (D.comp (map f) (map g))

/-- A natural transformation. -/
structure HTNat {C D : HTCat.{u, v}} (F G : HTFun C D) where
  app : (A : C.Obj) → D.Hom (F.obj A) (G.obj A)
  natural : {A B : C.Obj} → (f : C.Hom A B) →
    Path (D.comp (F.map f) (app B)) (D.comp (app A) (G.map f))

/-! ## Presheaf categories -/

/-- A presheaf: sections over each object, with contravariant restriction. -/
structure HTPSh (C : HTCat.{u, v}) where
  sec : C.Obj → Type v
  res : {A B : C.Obj} → C.Hom A B → sec B → sec A
  res_id : (A : C.Obj) → (s : sec A) → Path (res (C.id A) s) s
  res_comp : {A B E : C.Obj} → (f : C.Hom A B) → (g : C.Hom B E) →
    (s : sec E) → Path (res (C.comp f g) s) (res f (res g s))

/-- A morphism of presheaves. -/
structure HTPShMor {C : HTCat.{u, v}} (F G : HTPSh C) where
  comp_at : (A : C.Obj) → F.sec A → G.sec A
  nat : {A B : C.Obj} → (f : C.Hom A B) → (s : F.sec B) →
    Path (comp_at A (F.res f s)) (G.res f (comp_at B s))

/-! ## Presheaf identity morphism -/

/-- The identity morphism of a presheaf. -/
noncomputable def presheaf_id_mor (F : HTPSh C) : HTPShMor F F where
  comp_at := fun _ s => s
  nat := fun _ _ => Path.refl _

/-! ## Presheaf morphism composition -/

/-- The composite of two morphisms of presheaves. -/
noncomputable def presheaf_comp_mor {F G H : HTPSh C}
    (α : HTPShMor F G) (β : HTPShMor G H) : HTPShMor F H where
  comp_at := fun A s => β.comp_at A (α.comp_at A s)
  nat := fun {A B} f s =>
    Path.trans
      (congrArg (β.comp_at A) (α.nat f s))
      (β.nat f (α.comp_at B s))

/-! ## Category laws for presheaf morphisms -/

theorem presheaf_id_left (F G : HTPSh C)
    (α : HTPShMor F G) (A : C.Obj) (s : F.sec A) :
    (presheaf_comp_mor (presheaf_id_mor F) α).comp_at A s =
    α.comp_at A s := rfl

theorem presheaf_id_right (F G : HTPSh C)
    (α : HTPShMor F G) (A : C.Obj) (s : F.sec A) :
    (presheaf_comp_mor α (presheaf_id_mor G)).comp_at A s =
    α.comp_at A s := rfl

theorem presheaf_comp_assoc {F G H K : HTPSh C}
    (α : HTPShMor F G) (β : HTPShMor G H) (γ : HTPShMor H K)
    (A : C.Obj) (s : F.sec A) :
    (presheaf_comp_mor (presheaf_comp_mor α β) γ).comp_at A s =
    (presheaf_comp_mor α (presheaf_comp_mor β γ)).comp_at A s := rfl

/-! ## Grothendieck topology -/

/-- A sieve on `c`: a family of morphisms into `c` closed under precomposition. -/
structure HTSieve (C : HTCat.{u, v}) (c : C.Obj) where
  mem : {d : C.Obj} → C.Hom d c → Prop
  closed : {d e : C.Obj} → (f : C.Hom d c) → (g : C.Hom e d) →
    mem f → mem (C.comp g f)

/-- The maximal sieve: all morphisms into an object. -/
noncomputable def maxSieve (C : HTCat.{u, v}) (c : C.Obj) : HTSieve C c where
  mem := fun _ => True
  closed := fun _ _ _ => True.intro

@[ext] theorem HTSieve.ext {c : C.Obj} {S T : HTSieve C c}
    (h : ∀ {d : C.Obj} (f : C.Hom d c), S.mem f ↔ T.mem f) : S = T := by
  cases S with
  | mk m₁ _ =>
    cases T with
    | mk m₂ _ =>
      have : @m₁ = @m₂ := funext fun d => funext fun f => propext (h f)
      cases this
      rfl

/-- The pullback of a sieve on `c` along `f : d ⟶ c`: the `g` with `g` then `f` in the
sieve. -/
def HTSieve.pullback {c : C.Obj} (S : HTSieve C c) {d : C.Obj} (f : C.Hom d c) :
    HTSieve C d where
  mem := fun g => S.mem (C.comp g f)
  closed := fun g h hg => by
    rw [(C.assoc h g f).toEq]
    exact S.closed _ h hg

/-- The intersection of two sieves. -/
def HTSieve.inter {c : C.Obj} (S T : HTSieve C c) : HTSieve C c where
  mem := fun f => S.mem f ∧ T.mem f
  closed := fun f g h => ⟨S.closed f g h.1, T.closed f g h.2⟩

/-- Pulling a sieve back along one of its members gives the maximal sieve. -/
theorem HTSieve.pullback_of_mem {c : C.Obj} (S : HTSieve C c) {d : C.Obj} {f : C.Hom d c}
    (hf : S.mem f) : S.pullback f = maxSieve C d :=
  HTSieve.ext fun g => ⟨fun _ => True.intro, fun _ => S.closed f g hf⟩

/-- A Grothendieck topology (Mac Lane and Moerdijk, III.2, Definition 1). -/
structure HTGTop (C : HTCat.{u, v}) where
  /-- The covering sieves of each object. -/
  cov : (c : C.Obj) → HTSieve C c → Prop
  /-- The maximal sieve covers. -/
  max_cov : (c : C.Obj) → cov c (maxSieve C c)
  /-- Covers are stable under pullback. -/
  pull_cov : {c d : C.Obj} → {S : HTSieve C c} → cov c S → (f : C.Hom d c) →
    cov d (S.pullback f)
  /-- A sieve covers if its pullbacks along the members of a cover do. -/
  local_cov : {c : C.Obj} → {S : HTSieve C c} → cov c S → (T : HTSieve C c) →
    (∀ {d : C.Obj} (f : C.Hom d c), S.mem f → cov d (T.pullback f)) → cov c T

/-- A sieve that contains a cover is a cover. -/
theorem HTGTop.cov_of_le (J : HTGTop C) {c : C.Obj} {S T : HTSieve C c} (hS : J.cov c S)
    (h : ∀ {d : C.Obj} (f : C.Hom d c), S.mem f → T.mem f) : J.cov c T :=
  J.local_cov hS T fun f hf => by
    rw [T.pullback_of_mem (h f hf)]
    exact J.max_cov _

/-- Two covers have a common refinement, their intersection. -/
theorem HTGTop.cov_inter (J : HTGTop C) {c : C.Obj} {S T : HTSieve C c}
    (hS : J.cov c S) (hT : J.cov c T) : J.cov c (S.inter T) :=
  J.local_cov hS _ fun f hf =>
    J.cov_of_le (J.pull_cov hT f) fun g hg => ⟨S.closed f g hf, hg⟩

/-- The trivial topology: only the maximal sieves cover. -/
def trivialTop (C : HTCat.{u, v}) : HTGTop C where
  cov := fun c S => S = maxSieve C c
  max_cov := fun _ => rfl
  pull_cov := fun h f => by subst h; rfl
  local_cov := fun {c S} h T hT => by
    subst h
    refine HTSieve.ext fun f => ⟨fun _ => True.intro, fun _ => ?_⟩
    have h1 : (T.pullback f).mem (C.id _) := by
      rw [hT f True.intro]
      exact True.intro
    have h2 : T.mem (C.comp (C.id _) f) := h1
    rwa [(C.id_left f).toEq] at h2

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category with a Grothendieck topology on it. -/
structure HTSite where
  cat : HTCat.{u, v}
  top : HTGTop cat

/-! ## Topology basics -/

theorem max_sieve_covers (J : HTGTop C) (c : C.Obj) :
    J.cov c (maxSieve C c) := J.max_cov c

theorem sieve_closed {c : C.Obj} (S : HTSieve C c) {d e : C.Obj}
    (f : C.Hom d c) (g : C.Hom e d) (hf : S.mem f) :
    S.mem (C.comp g f) := S.closed f g hf

/-! ## Sheaf condition via path descent -/

/-- A matching family for `F` on a sieve: a section over the source of each member,
compatible with restriction. -/
structure HTMatch {C : HTCat.{u, v}} (F : HTPSh C) {c : C.Obj} (S : HTSieve C c) where
  fam : {d : C.Obj} → (f : C.Hom d c) → S.mem f → F.sec d
  compat : {d e : C.Obj} → (f : C.Hom d c) → (g : C.Hom e d) →
    (hf : S.mem f) →
    Path (F.res g (fam f hf)) (fam (C.comp g f) (S.closed f g hf))

/-- An amalgamation of a matching family: one section that restricts to all of it. -/
structure HTAmalg {C : HTCat.{u, v}} {F : HTPSh C} {c : C.Obj}
    {S : HTSieve C c} (m : HTMatch F S) where
  glob : F.sec c
  restricts : {d : C.Obj} → (f : C.Hom d c) → (hf : S.mem f) →
    Path (F.res f glob) (m.fam f hf)

/-- The sheaf condition: matching families on covers have exactly one amalgamation. -/
structure HTSheafCond {C : HTCat.{u, v}} (J : HTGTop C) (F : HTPSh C) where
  amalg : {c : C.Obj} → {S : HTSieve C c} →
    J.cov c S → (m : HTMatch F S) → HTAmalg m
  uniq : {c : C.Obj} → {S : HTSieve C c} →
    (hS : J.cov c S) → (m : HTMatch F S) →
    (a₁ a₂ : HTAmalg m) → a₁.glob = a₂.glob

/-- A sheaf. -/
structure HTSheaf (C : HTCat.{u, v}) (J : HTGTop C) where
  psh : HTPSh C
  cond : HTSheafCond J psh

/-! ## Amalgamation restricts correctly -/

/-- The glued section restricts to the given sections. -/
noncomputable def amalg_restricts {J : HTGTop C} {F : HTPSh C}
    {c : C.Obj} {S : HTSieve C c}
    (sc : HTSheafCond J F) (hS : J.cov c S) (m : HTMatch F S)
    {d : C.Obj} (f : C.Hom d c) (hf : S.mem f) :
    Path (F.res f (sc.amalg hS m).glob) (m.fam f hf) :=
  (sc.amalg hS m).restricts f hf

/-! ## Sheaf uniqueness -/

theorem sheaf_unique {J : HTGTop C} {F : HTPSh C}
    {c : C.Obj} {S : HTSieve C c}
    (sc : HTSheafCond J F) (hS : J.cov c S) (m : HTMatch F S)
    (a₁ a₂ : HTAmalg m) : a₁.glob = a₂.glob :=
  sc.uniq hS m a₁ a₂

/-! ## Amalgamation restriction via congrArg -/

/-- The restriction of the glued section along `f` and then `g` is the restriction of the given
section along `g`. -/
noncomputable def amalg_restrict_congr {J : HTGTop C} {F : HTPSh C}
    {c : C.Obj} {S : HTSieve C c}
    (sc : HTSheafCond J F) (hS : J.cov c S) (m : HTMatch F S)
    {d e : C.Obj} (f : C.Hom d c) (g : C.Hom e d) (hf : S.mem f) :
    Path (F.res g (F.res f (sc.amalg hS m).glob))
         (F.res g (m.fam f hf)) :=
  congrArg (F.res g) ((sc.amalg hS m).restricts f hf)

/-- Every presheaf is a sheaf for the trivial topology: a matching family on the maximal
sieve is determined by its section at the identity. -/
noncomputable def trivialSheaf (F : HTPSh C) : HTSheafCond (trivialTop C) F where
  amalg := fun {c S} hS m =>
    have hid : S.mem (C.id c) := by
      have h : S = maxSieve C c := hS
      rw [h]; exact True.intro
    { glob := m.fam (C.id c) hid
      restricts := fun f hf => Path.ofEq <| by
        rw [(m.compat (C.id c) f hid).toEq]
        have key : ∀ {g : C.Hom _ c} (hg : S.mem g), g = f → m.fam g hg = m.fam f hf := by
          intro g hg h
          subst h
          rfl
        exact key _ (C.id_right f).toEq }
  uniq := fun {c S} hS m a₁ a₂ => by
    have h : S = maxSieve C c := hS
    have hid : S.mem (C.id c) := by rw [h]; exact True.intro
    rw [← (F.res_id c a₁.glob).toEq, ← (F.res_id c a₂.glob).toEq,
      (a₁.restricts _ hid).toEq, (a₂.restricts _ hid).toEq]

/-! ## Adjunctions -/

/-- An adjunction, `L` left adjoint to `R`, by unit, counit and the triangle laws. -/
structure HTAdj {C D : HTCat.{u, v}} (L : HTFun C D) (R : HTFun D C) where
  unit : (A : C.Obj) → C.Hom A (R.obj (L.obj A))
  counit : (B : D.Obj) → D.Hom (L.obj (R.obj B)) B
  unit_nat : {A B : C.Obj} → (f : C.Hom A B) →
    Path (C.comp f (unit B)) (C.comp (unit A) (R.map (L.map f)))
  counit_nat : {A B : D.Obj} → (f : D.Hom A B) →
    Path (D.comp (L.map (R.map f)) (counit B)) (D.comp (counit A) f)
  tri_L : (A : C.Obj) →
    Path (D.comp (L.map (unit A)) (counit (L.obj A))) (D.id (L.obj A))
  tri_R : (B : D.Obj) →
    Path (C.comp (unit (R.obj B)) (R.map (counit B))) (C.id (R.obj B))

/-- An object with exactly one morphism from every object. -/
structure HTTerminal (C : HTCat.{u, v}) where
  obj : C.Obj
  arrow : (A : C.Obj) → C.Hom A obj
  uniq : {A : C.Obj} → (f : C.Hom A obj) → Path f (arrow A)

/-- Two morphisms into the image of a terminal object under a right adjoint are
equal.  `HTAdj.mapTerminal` adds that such a morphism exists. -/
theorem HTAdj.map_terminal {C D : HTCat.{u, v}} {L : HTFun C D} {R : HTFun D C}
    (adj : HTAdj L R) (T : HTTerminal D) {X : C.Obj} (f g : C.Hom X (R.obj T.obj)) :
    f = g := by
  have key : ∀ f : C.Hom X (R.obj T.obj),
      f = C.comp (adj.unit X) (R.map (T.arrow (L.obj X))) := by
    intro f
    rw [← (T.uniq (D.comp (L.map f) (adj.counit T.obj))).proof, (R.map_comp _ _).proof,
      ← (C.assoc _ _ _).proof, ← (adj.unit_nat f).proof, (C.assoc _ _ _).proof,
      (adj.tri_R _).proof, (C.id_right _).proof]
  exact (key f).trans (key g).symm

/-- A right adjoint sends a terminal object to a terminal object. -/
noncomputable def HTAdj.mapTerminal {C D : HTCat.{u, v}} {L : HTFun C D} {R : HTFun D C}
    (adj : HTAdj L R) (T : HTTerminal D) : HTTerminal C where
  obj := R.obj T.obj
  arrow := fun X => C.comp (adj.unit X) (R.map (T.arrow (L.obj X)))
  uniq := fun f => Path.ofEq (adj.map_terminal T f _)

/-- The category of types and functions. -/
noncomputable def typeCat : HTCat.{1, 0} where
  Obj := Type
  Hom := fun A B => A → B
  id := fun _ x => x
  comp := fun f g x => g (f x)
  assoc := fun _ _ _ => Path.refl _
  id_left := fun _ => Path.refl _
  id_right := fun _ => Path.refl _

/-- The functor that sends every type to `Bool` and every function to the identity. -/
noncomputable def constBool : HTFun typeCat typeCat where
  obj := fun _ => Bool
  map := fun _ x => x
  map_id := fun _ => Path.refl _
  map_comp := fun _ _ => Path.refl _

/-- `constBool` has no left adjoint, because it does not send the one-point type to a
terminal object. -/
theorem constBool_no_left_adjoint (L : HTFun typeCat typeCat) :
    ¬ Nonempty (HTAdj L constBool) := by
  rintro ⟨adj⟩
  let one : HTTerminal typeCat := ⟨Unit, fun _ _ => (), fun _ => Path.ofEq rfl⟩
  have h : (fun _ => true : Unit → Bool) = fun _ => false :=
    adj.map_terminal one (X := Unit) _ _
  exact Bool.noConfusion (congrFun h ())

/-- The functor `X ↦ X × A` on types. -/
noncomputable def prodFun (A : Type) : HTFun typeCat typeCat where
  obj := fun X => X × A
  map := fun f p => (f p.1, p.2)
  map_id := fun _ => Path.refl _
  map_comp := fun _ _ => Path.refl _

/-- The functor `X ↦ (A → X)` on types. -/
noncomputable def expFun (A : Type) : HTFun typeCat typeCat where
  obj := fun X => A → X
  map := fun f h a => f (h a)
  map_id := fun _ => Path.refl _
  map_comp := fun _ _ => Path.refl _

/-- Product with `A` is left adjoint to the functions out of `A`: the unit is pairing and
the counit is evaluation. -/
noncomputable def expAdj (A : Type) : HTAdj (prodFun A) (expFun A) where
  unit := fun _ x a => (x, a)
  counit := fun _ p => p.1 p.2
  unit_nat := fun _ => Path.refl _
  counit_nat := fun _ => Path.refl _
  tri_L := fun _ => Path.refl _
  tri_R := fun _ => Path.refl _

/-! ## Functor composition preserves identity via trans -/

/-- A composite of two functors respects identities. -/
noncomputable def fun_comp_id {C D E : HTCat.{u, v}}
    (F : HTFun C D) (G : HTFun D E) (A : C.Obj) :
    Path (G.map (F.map (C.id A))) (E.id (G.obj (F.obj A))) :=
  Path.trans (congrArg G.map (F.map_id A)) (G.map_id (F.obj A))

/-! ## Functor composition preserves composition via trans -/

/-- A composite of two functors respects composition. -/
noncomputable def fun_comp_comp {C D E : HTCat.{u, v}}
    (F : HTFun C D) (G : HTFun D E)
    {A B K : C.Obj} (f : C.Hom A B) (g : C.Hom B K) :
    Path (G.map (F.map (C.comp f g)))
         (E.comp (G.map (F.map f)) (G.map (F.map g))) :=
  Path.trans (congrArg G.map (F.map_comp f g)) (G.map_comp (F.map f) (F.map g))

/-! ## Amalgamation of local data -/

/-- The data of a matching family again, with the topology and the sieve as parameters;
`descent_to_match` is the comparison. -/
structure HTDescent {C : HTCat.{u, v}} {J : HTGTop C}
    {c : C.Obj} {S : HTSieve C c} (F : HTPSh C) where
  loc : {d : C.Obj} → (f : C.Hom d c) → S.mem f → F.sec d
  cocycle : {d e : C.Obj} → (f : C.Hom d c) → (g : C.Hom e d) →
    (hf : S.mem f) →
    Path (F.res g (loc f hf)) (loc (C.comp g f) (S.closed f g hf))

/-! ## Descent datum to matching family -/

/-- A descent datum is a matching family. -/
noncomputable def descent_to_match {J : HTGTop C} {c : C.Obj}
    {S : HTSieve C c} {F : HTPSh C}
    (dd : HTDescent (C := C) (J := J) (S := S) F) : HTMatch F S where
  fam := dd.loc
  compat := dd.cocycle

/-! ## Sheaf descent yields global section -/

/-- The section of a sheaf that a descent datum defines. -/
noncomputable def sheaf_descent {J : HTGTop C} {c : C.Obj}
    {S : HTSieve C c} {F : HTPSh C}
    (sc : HTSheafCond J F) (hS : J.cov c S)
    (dd : HTDescent (C := C) (J := J) (S := S) F) : F.sec c :=
  (sc.amalg hS (descent_to_match dd)).glob

/-! ## Descended section restricts to local data -/

/-- The glued section restricts to the sections of the descent datum. -/
noncomputable def descended_restricts {J : HTGTop C} {c : C.Obj}
    {S : HTSieve C c} {F : HTPSh C}
    (sc : HTSheafCond J F) (hS : J.cov c S)
    (dd : HTDescent (C := C) (J := J) (S := S) F)
    {d : C.Obj} (f : C.Hom d c) (hf : S.mem f) :
    Path (F.res f (sheaf_descent sc hS dd)) (dd.loc f hf) :=
  (sc.amalg hS (descent_to_match dd)).restricts f hf

/-! ## Representable presheaf and Yoneda -/

/-- The presheaf of morphisms into `c`. -/
noncomputable def yoneda (C : HTCat.{u, v}) (c : C.Obj) : HTPSh C where
  sec := fun d => C.Hom d c
  res := fun f g => C.comp f g
  res_id := fun _ s => C.id_left s
  res_comp := fun f g s => C.assoc f g s

/-! ## Yoneda forward map -/

/-- The section that a morphism from a representable presheaf defines. -/
noncomputable def yoneda_fwd {c : C.Obj} {F : HTPSh C}
    (α : HTPShMor (yoneda C c) F) : F.sec c :=
  α.comp_at c (C.id c)

/-! ## Yoneda backward map -/

/-- The morphism from a representable presheaf that a section defines. -/
noncomputable def yoneda_bwd {c : C.Obj} {F : HTPSh C}
    (s : F.sec c) : HTPShMor (yoneda C c) F where
  comp_at := fun _ f => F.res f s
  nat := fun f g => F.res_comp f g s

/-! ## Yoneda roundtrip -/

/-- The section of the morphism that `s` defines is `s`. -/
noncomputable def yoneda_roundtrip {c : C.Obj} {F : HTPSh C} (s : F.sec c) :
    Path (yoneda_fwd (yoneda_bwd s)) s :=
  F.res_id c s

/-- The other roundtrip, component by component: the components of a morphism out of
`yoneda C c` are determined by the section that it gives at the identity.  Its naturality
path `nat` need not be. -/
noncomputable def yoneda_roundtrip' {c : C.Obj} {F : HTPSh C}
    (α : HTPShMor (yoneda C c) F) {d : C.Obj} (f : C.Hom d c) :
    Path ((yoneda_bwd (yoneda_fwd α)).comp_at d f) (α.comp_at d f) :=
  Path.trans (Path.symm (α.nat f (C.id c))) (congrArg (α.comp_at d) (C.id_right f))

/-! ## Example: sheaves on the category of types -/

/-- The topology on types in which a sieve covers `X` when its maps are jointly
surjective. -/
def surjTop : HTGTop typeCat where
  cov := fun X S => ∀ x : X, ∃ (D : Type) (f : D → X) (y : D), S.mem (d := D) f ∧ f y = x
  max_cov := fun X x => ⟨X, fun y => y, x, True.intro, rfl⟩
  pull_cov := fun {X Y S} hS f y => by
    obtain ⟨D, g, z, hg, hz⟩ := hS (f y)
    refine ⟨Unit, fun _ => y, (), ?_, rfl⟩
    have h : S.mem (d := Unit) (fun _ => g z) :=
      S.closed (d := D) (e := Unit) g (fun _ => z) hg
    rw [hz] at h
    exact h
  local_cov := fun {X S} hS T hT x => by
    obtain ⟨D, f, y, hf, rfl⟩ := hS x
    obtain ⟨E, g, z, hg, rfl⟩ := hT f hf y
    exact ⟨E, fun e => f (g e), z, hg, rfl⟩

/-- A cover for `surjTop` contains the map from the one-point type to any point. -/
theorem surjTop_point {X : Type} {S : HTSieve typeCat X} (hS : surjTop.cov X S) (x : X) :
    S.mem (d := Unit) (fun _ => x) := by
  obtain ⟨D, f, y, hf, rfl⟩ := hS x
  exact S.closed (d := D) (e := Unit) f (fun _ => y) hf

/-- For every type `Y`, the presheaf of functions into `Y` is a sheaf for `surjTop`: functions
on the sources of a jointly surjective family that match glue to exactly one function. -/
noncomputable def homSheaf (Y : Type) : HTSheafCond surjTop (yoneda typeCat Y) where
  amalg := fun {X S} hS m =>
    { glob := fun x => m.fam (d := Unit) (fun _ => x) (surjTop_point hS x) ()
      restricts := fun {D} f hf => Path.ofEq <| funext fun y =>
        (congrFun (m.compat (d := D) (e := Unit) f (fun _ => y) hf).toEq ()).symm }
  uniq := fun {X S} hS m a₁ a₂ => funext fun x => by
    have h₁ := congrFun (a₁.restricts (d := Unit) _ (surjTop_point hS x)).toEq ()
    have h₂ := congrFun (a₂.restricts (d := Unit) _ (surjTop_point hS x)).toEq ()
    exact h₁.trans h₂.symm

/-- A sheaf for `surjTop` has at most one section over the empty type, because the empty
sieve covers it. -/
theorem surjTop_sheaf_empty {F : HTPSh typeCat} (h : HTSheafCond surjTop F)
    (s t : F.sec Empty) : s = t :=
  let S : HTSieve typeCat Empty := ⟨fun _ => False, fun _ _ h => h⟩
  let m : HTMatch F S := ⟨fun _ h => h.elim, fun _ _ h => h.elim⟩
  h.uniq (S := S) (fun x => x.elim) m ⟨s, fun _ h => h.elim⟩ ⟨t, fun _ h => h.elim⟩

/-- The constant presheaf `Bool` on types. -/
noncomputable def constBoolPsh : HTPSh typeCat where
  sec := fun _ => Bool
  res := fun _ s => s
  res_id := fun _ _ => Path.refl _
  res_comp := fun _ _ _ => Path.refl _

/-- The constant presheaf `Bool` is not a sheaf for `surjTop`, although it is one for the
trivial topology (`trivialSheaf`). -/
theorem constBoolPsh_not_sheaf : ¬ Nonempty (HTSheafCond surjTop constBoolPsh) :=
  fun ⟨h⟩ => Bool.noConfusion (surjTop_sheaf_empty h true false)

/-- Calling a sieve a cover when it contains the identity or a map from a nonempty type
satisfies `max_cov` but is not a topology: the sieve on `Bool` of the maps with only the value
`true` would cover, and its pullback along the point `false` contains only maps from empty
types. -/
theorem no_top_of_nonempty :
    ¬ ∃ J : HTGTop typeCat, ∀ (X : Type) (S : HTSieve typeCat X), J.cov X S ↔
      (S.mem (typeCat.id X) ∨ ∃ (D : Type) (f : D → X), S.mem (d := D) f ∧ Nonempty D) := by
  rintro ⟨J, hJ⟩
  let S : HTSieve typeCat Bool :=
    { mem := fun {D} (f : D → Bool) => ∀ y, f y = true
      closed := fun _ g h y => h (g y) }
  have hS : J.cov Bool S :=
    (hJ Bool S).2 (Or.inr ⟨Unit, fun _ => true, fun _ => rfl, ⟨()⟩⟩)
  rcases (hJ Unit _).1 (J.pull_cov hS (d := Unit) (fun _ => false)) with h | ⟨D, f, h, ⟨y⟩⟩
  · exact Bool.noConfusion (h ())
  · exact Bool.noConfusion (h y)

/-! ## Natural transformation vertical composition -/

/-- The vertical composite of two natural transformations. -/
noncomputable def nat_vcomp {C D : HTCat.{u, v}} {F G H : HTFun C D}
    (α : HTNat F G) (β : HTNat G H) : HTNat F H where
  app := fun A => D.comp (α.app A) (β.app A)
  natural := fun {A B} f =>
    Path.trans
      (Path.symm (D.assoc (F.map f) (α.app B) (β.app B)))
      (Path.trans
        (congrArg (fun h => D.comp h (β.app B)) (α.natural f))
        (Path.trans
          (D.assoc (α.app A) (G.map f) (β.app B))
          (Path.trans
            (congrArg (D.comp (α.app A)) (β.natural f))
            (Path.symm (D.assoc (α.app A) (β.app A) (H.map f))))))

/-! ## Identity natural transformation -/

/-- The identity natural transformation. -/
noncomputable def nat_id {C D : HTCat.{u, v}} (F : HTFun C D) : HTNat F F where
  app := fun A => D.id (F.obj A)
  natural := fun f =>
    Path.trans (D.id_right (F.map f)) (Path.symm (D.id_left (F.map f)))

/-! ## Plus construction -/

/-- A plus construction of `F` (Mac Lane and Moerdijk, III.5), described by what its sections
are: each one is glued from a matching family of `F` on a cover, and two matching families glue
to the same section exactly when they agree on a common refinement.  `HTSheafCond.plus` and
`constBoolPlus` are instances; existence for an arbitrary presheaf is not proved here. -/
structure HTPlusConstr {C : HTCat.{u, v}} (J : HTGTop C) (F : HTPSh C) where
  sec' : C.Obj → Type v
  res' : {A B : C.Obj} → C.Hom A B → sec' B → sec' A
  res'_id : (A : C.Obj) → (s : sec' A) → Path (res' (C.id A) s) s
  res'_comp : {A B E : C.Obj} → (f : C.Hom A B) → (g : C.Hom B E) →
    (s : sec' E) → Path (res' (C.comp f g) s) (res' f (res' g s))
  /-- A section of `F` as a section of the plus construction. -/
  eta : (A : C.Obj) → F.sec A → sec' A
  /-- The section given by a matching family on a cover. -/
  glue : {c : C.Obj} → {S : HTSieve C c} → J.cov c S → HTMatch F S → sec' c
  /-- The glued section restricts to the family. -/
  glue_res : {c : C.Obj} → {S : HTSieve C c} → (hS : J.cov c S) → (m : HTMatch F S) →
    {d : C.Obj} → (f : C.Hom d c) → (hf : S.mem f) →
    Path (res' f (glue hS m)) (eta d (m.fam f hf))
  /-- Every section is glued from a matching family. -/
  glue_surj : {c : C.Obj} → (x : sec' c) →
    ∃ (S : HTSieve C c) (hS : J.cov c S) (m : HTMatch F S), glue hS m = x
  /-- Two families glue to the same section exactly when they agree on a common cover. -/
  glue_eq : {c : C.Obj} → {S T : HTSieve C c} → (hS : J.cov c S) → (hT : J.cov c T) →
    (m : HTMatch F S) → (n : HTMatch F T) →
    (glue hS m = glue hT n ↔ ∃ R : HTSieve C c, J.cov c R ∧
      ∀ {d : C.Obj} (f : C.Hom d c), R.mem f →
        ∃ (h₁ : S.mem f) (h₂ : T.mem f), m.fam f h₁ = n.fam f h₂)

/-- The matching family of the restrictions of one section. -/
noncomputable def HTMatch.ofSection {F : HTPSh C} {c : C.Obj} (S : HTSieve C c)
    (s : F.sec c) : HTMatch F S where
  fam := fun f _ => F.res f s
  compat := fun f g _ => Path.symm (F.res_comp g f s)

/-- `eta` glues the restrictions of a section over the maximal sieve. -/
theorem HTPlusConstr.eta_eq_glue {J : HTGTop C} {F : HTPSh C} (pc : HTPlusConstr J F)
    {c : C.Obj} (s : F.sec c) :
    pc.eta c s = pc.glue (J.max_cov c) (HTMatch.ofSection _ s) := by
  rw [← (pc.res'_id c (pc.glue (J.max_cov c) (HTMatch.ofSection _ s))).toEq,
    (pc.glue_res (J.max_cov c) (HTMatch.ofSection _ s) (C.id c) True.intro).toEq]
  exact _root_.congrArg (pc.eta c) (F.res_id c s).toEq.symm

/-- `eta` commutes with restriction. -/
noncomputable def HTPlusConstr.eta_res {J : HTGTop C} {F : HTPSh C} (pc : HTPlusConstr J F)
    {c d : C.Obj} (f : C.Hom d c) (s : F.sec c) :
    Path (pc.res' f (pc.eta c s)) (pc.eta d (F.res f s)) :=
  Path.trans (congrArg (pc.res' f) (Path.ofEq (pc.eta_eq_glue s)))
    (pc.glue_res (J.max_cov c) (HTMatch.ofSection _ s) f True.intro)

/-- Two sections of `F` become equal in the plus construction exactly when their restrictions
agree on a cover. -/
theorem HTPlusConstr.eta_eq_iff {J : HTGTop C} {F : HTPSh C} (pc : HTPlusConstr J F)
    {c : C.Obj} (s t : F.sec c) :
    pc.eta c s = pc.eta c t ↔ ∃ R : HTSieve C c, J.cov c R ∧
      ∀ {d : C.Obj} (f : C.Hom d c), R.mem f → F.res f s = F.res f t := by
  rw [pc.eta_eq_glue, pc.eta_eq_glue, pc.glue_eq]
  constructor
  · rintro ⟨R, hR, h⟩
    exact ⟨R, hR, fun f hf => (h f hf).2.2⟩
  · rintro ⟨R, hR, h⟩
    exact ⟨R, hR, fun f hf => ⟨True.intro, True.intro, h f hf⟩⟩

/-- A sheaf is its own plus construction. -/
noncomputable def HTSheafCond.plus {J : HTGTop C} {F : HTPSh C} (sc : HTSheafCond J F) :
    HTPlusConstr J F where
  sec' := F.sec
  res' := F.res
  res'_id := F.res_id
  res'_comp := F.res_comp
  eta := fun _ s => s
  glue := fun hS m => (sc.amalg hS m).glob
  glue_res := fun hS m _ f hf => (sc.amalg hS m).restricts f hf
  glue_surj := fun {c} x => ⟨_, J.max_cov c, HTMatch.ofSection _ x,
    sc.uniq (J.max_cov c) (HTMatch.ofSection _ x) _ ⟨x, fun _ _ => Path.refl _⟩⟩
  glue_eq := fun {c S T} hS hT m n => by
    constructor
    · intro h
      refine ⟨S.inter T, J.cov_inter hS hT, fun f hf => ⟨hf.1, hf.2, ?_⟩⟩
      rw [← ((sc.amalg hS m).restricts f hf.1).toEq, h]
      exact ((sc.amalg hT n).restricts f hf.2).toEq
    · rintro ⟨R, hR, h⟩
      let k : HTMatch F R := HTMatch.ofSection R (sc.amalg hS m).glob
      refine sc.uniq hR k ⟨_, fun _ _ => Path.refl _⟩ ⟨_, fun f hf => Path.ofEq ?_⟩
      obtain ⟨h₁, h₂, e⟩ := h f hf
      exact ((sc.amalg hT n).restricts f h₂).toEq.trans
        (e.symm.trans ((sc.amalg hS m).restricts f h₁).toEq.symm)

/-- A matching family of the constant presheaf `Bool` has the same value at all members of the
sieve, because any two of them agree after restriction to the empty type. -/
theorem constBoolPsh_match {X : Type} {S : HTSieve typeCat X} (m : HTMatch constBoolPsh S)
    {D E : Type} (f : D → X) (g : E → X) (hf : S.mem (d := D) f) (hg : S.mem (d := E) g) :
    m.fam (d := D) f hf = m.fam (d := E) g hg := by
  have key : ∀ {a b : Empty → X} (ha : S.mem (d := Empty) a) (hb : S.mem (d := Empty) b),
      m.fam (d := Empty) a ha = m.fam (d := Empty) b hb := by
    intro a b ha hb
    have h : a = b := funext fun x => x.elim
    subst h
    rfl
  exact (m.compat (d := D) (e := Empty) f (fun x => x.elim) hf).toEq.trans
    ((key _ _).trans (m.compat (d := E) (e := Empty) g (fun x => x.elim) hg).toEq.symm)

/-- The plus construction of the constant presheaf `Bool` for `surjTop`: its sections over `X`
are the functions `X → Bool` with only one value.  So there is one section over the empty type,
and two over every other type. -/
noncomputable def constBoolPlus : HTPlusConstr surjTop constBoolPsh where
  sec' := fun X => { h : X → Bool // ∀ x y, h x = h y }
  res' := fun f h => ⟨fun x => h.1 (f x), fun _ _ => h.2 _ _⟩
  res'_id := fun _ _ => Path.refl _
  res'_comp := fun _ _ _ => Path.refl _
  eta := fun _ b => ⟨fun _ => b, fun _ _ => rfl⟩
  glue := fun hS m => ⟨fun x => m.fam (d := Unit) (fun _ => x) (surjTop_point hS x),
    fun _ _ => constBoolPsh_match m _ _ _ _⟩
  glue_res := fun hS m _ f hf => Path.ofEq <| Subtype.ext <| funext fun y =>
    constBoolPsh_match m _ _ (surjTop_point hS (f y)) hf
  glue_surj := fun {X} h => by
    have hb : ∃ b, ∀ x, b = h.1 x := by
      by_cases hX : Nonempty X
      · obtain ⟨x⟩ := hX
        exact ⟨h.1 x, h.2 x⟩
      · exact ⟨true, fun x => (hX ⟨x⟩).elim⟩
    obtain ⟨b, hb⟩ := hb
    exact ⟨_, surjTop.max_cov X, HTMatch.ofSection (F := constBoolPsh) _ b,
      Subtype.ext (funext hb)⟩
  glue_eq := fun {X S T} hS hT m n => by
    constructor
    · intro h
      let R : HTSieve typeCat X :=
        { mem := fun f => Nonempty X ∧ (S.inter T).mem f
          closed := fun f g hf => ⟨hf.1, (S.inter T).closed f g hf.2⟩ }
      refine ⟨R, fun x => ⟨Unit, fun _ => x, (), ⟨⟨x⟩, surjTop_point hS x,
        surjTop_point hT x⟩, rfl⟩, ?_⟩
      rintro D f ⟨⟨x⟩, h₁, h₂⟩
      exact ⟨h₁, h₂, (constBoolPsh_match m _ _ h₁ (surjTop_point hS x)).trans
        ((congrFun (_root_.congrArg Subtype.val h) x).trans
          (constBoolPsh_match n _ _ (surjTop_point hT x) h₂))⟩
    · rintro ⟨R, hR, h⟩
      refine Subtype.ext (funext fun x => ?_)
      obtain ⟨_, _, e⟩ := h (d := Unit) _ (surjTop_point hR x)
      exact e

/-- In every plus construction of the constant presheaf `Bool` for `surjTop`, the two sections
over the empty type become equal. -/
theorem constBoolPsh_plus_empty (pc : HTPlusConstr surjTop constBoolPsh) :
    pc.eta Empty true = pc.eta Empty false :=
  (pc.eta_eq_iff (c := Empty) true false).2
    ⟨⟨fun _ => False, fun _ _ h => h⟩, fun x => x.elim, fun _ h => h.elim⟩

/-- Over the one-point type they stay different. -/
theorem constBoolPsh_plus_unit (pc : HTPlusConstr surjTop constBoolPsh) :
    pc.eta Unit true ≠ pc.eta Unit false := fun h => by
  obtain ⟨_, hR, h⟩ := (pc.eta_eq_iff (c := Unit) true false).1 h
  exact Bool.noConfusion (h (d := Unit) _ (surjTop_point hR ()))

/-- Restriction along an identity does nothing in the plus construction. -/
noncomputable def plus_id {J : HTGTop C} {F : HTPSh C}
    (pc : HTPlusConstr J F) (A : C.Obj) (s : pc.sec' A) :
    Path (pc.res' (C.id A) s) s := pc.res'_id A s

/-! ## Plus composition -/

/-- Restriction along a composite is restriction in two steps in the plus construction. -/
noncomputable def plus_comp {J : HTGTop C} {F : HTPSh C}
    (pc : HTPlusConstr J F) {A B E : C.Obj}
    (f : C.Hom A B) (g : C.Hom B E) (s : pc.sec' E) :
    Path (pc.res' (C.comp f g) s) (pc.res' f (pc.res' g s)) :=
  pc.res'_comp f g s

/-! ## Presheaf restriction coherence -/

/-- Restriction along a composite is restriction in two steps. -/
noncomputable def psh_res_coh (F : HTPSh C) {A B E : C.Obj}
    (f : C.Hom A B) (g : C.Hom B E) (s : F.sec E) :
    Path (F.res (C.comp f g) s) (F.res f (F.res g s)) :=
  F.res_comp f g s

/-! ## Symmetry of presheaf restriction -/

/-- Restriction in two steps is restriction along the composite. -/
noncomputable def psh_res_symm (F : HTPSh C) {A B E : C.Obj}
    (f : C.Hom A B) (g : C.Hom B E) (s : F.sec E) :
    Path (F.res f (F.res g s)) (F.res (C.comp f g) s) :=
  Path.symm (F.res_comp f g s)

/-! ## Functor map respects path -/

/-- A functor maps paths of morphisms to paths of morphisms. -/
noncomputable def fun_map_path {C D : HTCat.{u, v}} (F : HTFun C D)
    {A B : C.Obj} {f g : C.Hom A B} (p : Path f g) :
    Path (F.map f) (F.map g) :=
  congrArg F.map p

/-! ## Natural transformation identity component -/

theorem nat_id_comp {C D : HTCat.{u, v}} (F : HTFun C D) (A : C.Obj) :
    (nat_id F).app A = D.id (F.obj A) := rfl

/-! ## Descent restriction coherence via congrArg -/

/-- The restriction of the glued section in two steps. -/
noncomputable def descent_restrict_coh {J : HTGTop C}
    {c : C.Obj} {S : HTSieve C c} {F : HTPSh C}
    (sc : HTSheafCond J F) (hS : J.cov c S)
    (dd : HTDescent (C := C) (J := J) (S := S) F)
    {d e : C.Obj} (f : C.Hom d c) (g : C.Hom e d) (hf : S.mem f) :
    Path (F.res g (F.res f (sheaf_descent sc hS dd)))
         (F.res g (dd.loc f hf)) :=
  congrArg (F.res g) (descended_restricts sc hS dd f hf)

/-! ## Presheaf restriction identity -/

/-- Restriction along an identity does nothing. -/
noncomputable def psh_res_id (F : HTPSh C) (A : C.Obj) (s : F.sec A) :
    Path (F.res (C.id A) s) s := F.res_id A s

/-! ## Adjunction left triangle -/

/-- The left triangle identity of an adjunction. -/
noncomputable def adj_tri_L {C D : HTCat.{u, v}} {L : HTFun C D} {R : HTFun D C}
    (adj : HTAdj L R) (A : C.Obj) :
    Path (D.comp (L.map (adj.unit A)) (adj.counit (L.obj A)))
         (D.id (L.obj A)) := adj.tri_L A

/-! ## Adjunction right triangle -/

/-- The right triangle identity of an adjunction. -/
noncomputable def adj_tri_R {C D : HTCat.{u, v}} {L : HTFun C D} {R : HTFun D C}
    (adj : HTAdj L R) (B : D.Obj) :
    Path (C.comp (adj.unit (R.obj B)) (R.map (adj.counit B)))
         (C.id (R.obj B)) := adj.tri_R B

/-! ## Functor identity via map_id and congrArg -/

/-- The image of a morphism, composed with an identity, is the image. -/
noncomputable def fun_id_congr {C D : HTCat.{u, v}} (F : HTFun C D)
    {A B : C.Obj} (f : C.Hom A B) :
    Path (D.comp (F.map f) (D.id (F.obj B)))
         (F.map f) :=
  D.id_right (F.map f)

end HigherToposPaths
end Path
end ComputationalPaths
