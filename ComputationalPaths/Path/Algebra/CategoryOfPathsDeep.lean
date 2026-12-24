/-
  ComputationalPaths / Path / Algebra / CategoryOfPathsDeep.lean

  The free category on labelled steps
  ===================================

  The objects are the elements of one type `α`.  A step is a trivial step at a point or a
  name together with any two points, so there is a step between any two objects and no
  hom-set is empty.  A path is a list of composable steps, and composition is
  concatenation.  This is the free category on the graph of steps.  It is not the category
  of the library's `ComputationalPaths.Path`, whose paths carry an equation.

  Reversal `Path.symm` turns composites around, but it is no inverse: `p.trans p.symm` has
  twice the length of `p`.  A `PathFunctor` is given by a map of objects and a map of steps to
  steps, so it keeps the length.  Functors that send a step to a longer path aren't covered.

  The Yoneda lemma is stated for functors to types (`PathAction`): natural maps from the
  paths that start at `a` to `F` correspond to the elements of `F` at `a` (`yoneda_left_inv`,
  `yoneda_right_inv`).
-/

/-!
# The free category on labelled steps

`Path` here is a list of composable `Step`s, defined in this file; it is not the
library's type of computational paths.

* `trans_assoc`, `trans_nil_left`, `trans_nil_right`: the category laws.
* `symm_trans`, `length_trans_symm`: reversal turns composites around but is no inverse.
* `PathFunctor` maps steps to single steps, so it keeps the length.
* `yoneda_left_inv` and `yoneda_right_inv`: the Yoneda lemma for functors to types
  (`PathAction`).
* `Cell2` is equality of paths.
-/

namespace CompPaths.CategoryOfPaths

-- ============================================================
-- §1  Core Path Infrastructure
-- ============================================================

inductive Step (α : Type) : α → α → Type where
  | refl : (a : α) → Step α a a
  | rule : (name : String) → (a b : α) → Step α a b

inductive Path (α : Type) : α → α → Type where
  | nil  : (a : α) → Path α a a
  | cons : Step α a b → Path α b c → Path α a c

noncomputable def Path.trans : Path α a b → Path α b c → Path α a c
  | .nil _, q => q
  | .cons s p, q => .cons s (p.trans q)

noncomputable def Path.single (s : Step α a b) : Path α a b :=
  .cons s (.nil _)

noncomputable def Step.symm : Step α a b → Step α b a
  | .refl a => .refl a
  | .rule n a b => .rule (n ++ "⁻¹") b a

noncomputable def Path.symm : Path α a b → Path α b a
  | .nil a => .nil a
  | .cons s p => p.symm.trans (.cons s.symm (.nil _))

noncomputable def Path.length : Path α a b → Nat
  | .nil _ => 0
  | .cons _ p => 1 + p.length

-- ============================================================
-- §2  Category Laws
-- ============================================================

/-- Theorem 1 -/
theorem trans_nil_left (p : Path α a b) :
    Path.trans (Path.nil a) p = p := rfl

/-- Theorem 2 -/
theorem trans_nil_right (p : Path α a b) :
    Path.trans p (Path.nil b) = p := by
  induction p with
  | nil _ => rfl
  | cons s _ ih => simp [Path.trans, ih]

/-- Theorem 3 -/
theorem trans_assoc (p : Path α a b) (q : Path α b c) (r : Path α c d) :
    Path.trans (Path.trans p q) r = Path.trans p (Path.trans q r) := by
  induction p with
  | nil _ => simp [Path.trans]
  | cons s _ ih => simp [Path.trans, ih]

/-- Theorem 4 -/
theorem length_trans (p : Path α a b) (q : Path α b c) :
    (Path.trans p q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [Path.trans, Path.length]
  | cons s _ ih => simp [Path.trans, Path.length, ih, Nat.add_assoc]

/-- Theorem 5 -/
def single_length (s : Step α a b) :
    (Path.single s).length = 1 := by
  simp [Path.single, Path.length]

-- ============================================================
-- §3  Reversal
-- ============================================================

/-- Theorem 6 -/
def step_refl_symm (a : α) :
    Step.symm (Step.refl a) = Step.refl a := rfl

/-- Theorem 7 -/
def step_rule_symm (n : String) (a b : α) :
    Step.symm (Step.rule n a b) = Step.rule (n ++ "⁻¹") b a := rfl

/-- Theorem 8 -/
theorem symm_trans (p : Path α a b) (q : Path α b c) :
    (Path.trans p q).symm = Path.trans q.symm p.symm := by
  induction p with
  | nil _ => simp [Path.trans, Path.symm, trans_nil_right]
  | cons s _ ih => simp [Path.trans, Path.symm, ih, trans_assoc]

/-- Theorem 9 -/
theorem symm_nil (a : α) : (Path.nil a : Path α a a).symm = Path.nil a := rfl

/-- Theorem 10 -/
theorem length_symm (p : Path α a b) : p.symm.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons s _ ih =>
    simp [Path.symm, length_trans, ih, Path.length]
    omega

/-- Reversal is no inverse: going along a path and back has twice its length. -/
theorem length_trans_symm (p : Path α a b) : (p.trans p.symm).length = 2 * p.length := by
  rw [length_trans, length_symm]
  omega

-- ============================================================
-- §4  Hom-set Structure
-- ============================================================

structure Hom (α : Type) (a b : α) where
  path : Path α a b

noncomputable def Hom.id (a : α) : Hom α a a := ⟨Path.nil a⟩

noncomputable def Hom.comp (f : Hom α a b) (g : Hom α b c) : Hom α a c :=
  ⟨f.path.trans g.path⟩

/-- Theorem 11 -/
theorem hom_comp_id_left (f : Hom α a b) :
    Hom.comp (Hom.id a) f = f := by
  simp [Hom.comp, Hom.id, trans_nil_left]

/-- Theorem 12 -/
theorem hom_comp_id_right (f : Hom α a b) :
    Hom.comp f (Hom.id b) = f := by
  simp [Hom.comp, Hom.id, trans_nil_right]

/-- Theorem 13 -/
theorem hom_comp_assoc (f : Hom α a b) (g : Hom α b c) (h : Hom α c d) :
    Hom.comp (Hom.comp f g) h = Hom.comp f (Hom.comp g h) := by
  simp [Hom.comp, trans_assoc]

-- ============================================================
-- §5  Functors Between Path Categories
-- ============================================================

structure PathFunctor (α β : Type) where
  mapObj : α → β
  mapStep : {a b : α} → Step α a b → Step β (mapObj a) (mapObj b)

noncomputable def PathFunctor.mapPath (F : PathFunctor α β) :
    Path α a b → Path β (F.mapObj a) (F.mapObj b)
  | .nil a => .nil (F.mapObj a)
  | .cons s p => .cons (F.mapStep s) (F.mapPath p)

/-- Theorem 14 -/
theorem functor_preserves_nil (F : PathFunctor α β) (a : α) :
    F.mapPath (Path.nil a) = Path.nil (F.mapObj a) := rfl

/-- Theorem 15 -/
theorem functor_preserves_trans (F : PathFunctor α β)
    (p : Path α a b) (q : Path α b c) :
    F.mapPath (Path.trans p q) = Path.trans (F.mapPath p) (F.mapPath q) := by
  induction p with
  | nil _ => simp [Path.trans, PathFunctor.mapPath]
  | cons s _ ih => simp [Path.trans, PathFunctor.mapPath, ih]

/-- Theorem 16 -/
theorem functor_preserves_length (F : PathFunctor α β) (p : Path α a b) :
    (F.mapPath p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons s _ ih => simp [PathFunctor.mapPath, Path.length, ih]

/-- Theorem 17 -/
def functor_preserves_single (F : PathFunctor α β) (s : Step α a b) :
    F.mapPath (Path.single s) = Path.single (F.mapStep s) := by
  simp [Path.single, PathFunctor.mapPath]

-- ============================================================
-- §6  Identity and Composition of Functors
-- ============================================================

noncomputable def PathFunctor.idFunctor (α : Type) : PathFunctor α α where
  mapObj := id
  mapStep := id

/-- Theorem 18 -/
theorem idFunctor_mapPath (p : Path α a b) :
    (PathFunctor.idFunctor α).mapPath p = p := by
  induction p with
  | nil _ => rfl
  | cons s _ ih =>
    simp [PathFunctor.mapPath, PathFunctor.idFunctor]
    exact ih

noncomputable def PathFunctor.comp (F : PathFunctor α β) (G : PathFunctor β γ) :
    PathFunctor α γ where
  mapObj := G.mapObj ∘ F.mapObj
  mapStep := fun s => G.mapStep (F.mapStep s)

/-- Theorem 19 -/
theorem comp_functor_mapPath (F : PathFunctor α β) (G : PathFunctor β γ)
    (p : Path α a b) :
    (PathFunctor.comp F G).mapPath p = G.mapPath (F.mapPath p) := by
  induction p with
  | nil _ => rfl
  | cons s _ ih =>
    simp [PathFunctor.mapPath, PathFunctor.comp]
    exact ih

-- ============================================================
-- §7  Natural Transformations = Path Families
-- ============================================================

structure PathNatTrans (F G : PathFunctor α β) where
  component : (a : α) → Path β (F.mapObj a) (G.mapObj a)
  naturality : ∀ {a b : α} (s : Step α a b),
    Path.trans (F.mapPath (Path.single s)) (component b) =
    Path.trans (component a) (G.mapPath (Path.single s))

/-- Theorem 20 -/
noncomputable def PathNatTrans.idNat (F : PathFunctor α β) : PathNatTrans F F where
  component := fun a => Path.nil (F.mapObj a)
  naturality := fun {a b} s => by
    simp [Path.trans, PathFunctor.mapPath, Path.single, trans_nil_right]

/-- Theorem 21: vcomp components with id on left. -/
theorem natTrans_vcomp_id_left_component {F G : PathFunctor α β}
    (η : PathNatTrans F G) (a : α) :
    Path.trans (Path.nil (F.mapObj a)) (η.component a) =
    η.component a := by
  simp [trans_nil_left]

/-- Theorem 22: vcomp components with id on right. -/
theorem natTrans_vcomp_id_right_component {F G : PathFunctor α β}
    (η : PathNatTrans F G) (a : α) :
    Path.trans (η.component a) (Path.nil (G.mapObj a)) =
    η.component a := by
  simp [trans_nil_right]

-- ============================================================
-- §8  Whiskering
-- ============================================================

noncomputable def whiskerLeft' {α β : Type} {F G : PathFunctor α β}
    (a : α) {x : β}
    (p : Path β x (F.mapObj a)) (η : PathNatTrans F G) :
    Path β x (G.mapObj a) :=
  Path.trans p (η.component a)

noncomputable def whiskerRight' {α β : Type} {F G : PathFunctor α β}
    (a : α) (η : PathNatTrans F G) {y : β}
    (p : Path β (G.mapObj a) y) :
    Path β (F.mapObj a) y :=
  Path.trans (η.component a) p

/-- Theorem 23 -/
theorem whiskerLeft_nil' {α β : Type} {F G : PathFunctor α β}
    (η : PathNatTrans F G) (a : α) :
    whiskerLeft' a (Path.nil (F.mapObj a)) η = η.component a := by
  simp [whiskerLeft', trans_nil_left]

/-- Theorem 24 -/
theorem whiskerRight_nil' {α β : Type} {F G : PathFunctor α β}
    (η : PathNatTrans F G) (a : α) :
    whiskerRight' a η (Path.nil (G.mapObj a)) = η.component a := by
  simp [whiskerRight', trans_nil_right]

/-- Theorem 25 -/
theorem whiskerLeft_trans' {α β : Type} {F G : PathFunctor α β}
    (a : α) {x x' : β}
    (p : Path β x (F.mapObj a))
    (q : Path β x' x)
    (η : PathNatTrans F G) :
    whiskerLeft' a (Path.trans q p) η =
    Path.trans q (whiskerLeft' a p η) := by
  simp [whiskerLeft', trans_assoc]

-- ============================================================
-- §9  Constant Functor
-- ============================================================

noncomputable def PathFunctor.const (α : Type) (b : β) : PathFunctor α β where
  mapObj := fun _ => b
  mapStep := fun _ => Step.refl b

/-- Theorem 26 -/
theorem const_functor_length (b : β) (p : Path α a c) :
    ((PathFunctor.const α b).mapPath p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons s _ ih =>
    show 1 + ((PathFunctor.const α b).mapPath _).length = 1 + _
    rw [ih]

-- ============================================================
-- §10  Path Category as Data
-- ============================================================

structure PathCat (α : Type) where
  carrier : α

noncomputable def PathCat.hom (a b : PathCat α) := Path α a.carrier b.carrier

/-- Theorem 27 -/
noncomputable def PathCat.idMor (a : PathCat α) : PathCat.hom a a :=
  Path.nil a.carrier

/-- Theorem 28 -/
noncomputable def PathCat.compMor {a b c : PathCat α}
    (f : PathCat.hom a b) (g : PathCat.hom b c) :
    PathCat.hom a c :=
  Path.trans f g

-- ============================================================
-- §11  Yoneda for Paths
-- ============================================================

noncomputable def yonedaObj (a : α) (x : α) := Path α a x

noncomputable def yonedaMap (a : α) {x y : α} (p : Path α x y) :
    yonedaObj a x → yonedaObj a y :=
  fun q => Path.trans q p

set_option backward.isDefEq.respectTransparency false in
/-- Theorem 29 -/
theorem yonedaMap_nil (a x : α) (q : yonedaObj a x) :
    yonedaMap a (Path.nil x) q = q := by
  simp [yonedaMap, trans_nil_right]

set_option backward.isDefEq.respectTransparency false in
/-- Theorem 30 -/
theorem yonedaMap_trans (a : α) (p : Path α x y) (q : Path α y z)
    (r : yonedaObj a x) :
    yonedaMap a (Path.trans p q) r =
    yonedaMap a q (yonedaMap a p r) := by
  simp [yonedaMap, trans_assoc]

/-- Theorem 31 -/
def yonedaMap_single (a : α) (s : Step α x y) (r : yonedaObj a x) :
    yonedaMap a (Path.single s) r =
    Path.trans r (Path.single s) := rfl

/-- Theorem 32: Yoneda preserves identity path. -/
theorem yonedaMap_id (a : α) (r : yonedaObj a a) :
    yonedaMap a (Path.nil a) r = r :=
  yonedaMap_nil a a r

/-- A functor from the category of paths to types. -/
structure PathAction (α : Type) where
  obj : α → Type
  map : {x y : α} → Path α x y → obj x → obj y
  map_nil : ∀ (x : α) (u : obj x), map (Path.nil x) u = u
  map_trans : ∀ {x y z : α} (p : Path α x y) (q : Path α y z) (u : obj x),
    map (p.trans q) u = map q (map p u)

/-- The paths that start at `a`, with composition as action. -/
noncomputable def yonedaAction (a : α) : PathAction α where
  obj := yonedaObj a
  map := yonedaMap a
  map_nil := yonedaMap_nil a
  map_trans := yonedaMap_trans a

/-- A natural map between functors to types. -/
structure ActionHom (F G : PathAction α) where
  app : (x : α) → F.obj x → G.obj x
  natural : ∀ {x y : α} (p : Path α x y) (u : F.obj x), app y (F.map p u) = G.map p (app x u)

/-- The element of `F` at `a` that belongs to a natural map: its value at the empty path. -/
def yonedaElement {a : α} {F : PathAction α} (η : ActionHom (yonedaAction a) F) : F.obj a :=
  η.app a (Path.nil a)

/-- The natural map that belongs to an element `u` of `F` at `a`: it sends a path to the image of
`u` along this path. -/
noncomputable def yonedaHom {a : α} (F : PathAction α) (u : F.obj a) :
    ActionHom (yonedaAction a) F where
  app := fun _ p => F.map p u
  natural := fun p q => F.map_trans q p u

/-- Yoneda lemma, first half: an element is recovered from its natural map. -/
theorem yoneda_left_inv {a : α} (F : PathAction α) (u : F.obj a) :
    yonedaElement (yonedaHom F u) = u :=
  F.map_nil a u

/-- Yoneda lemma, second half: a natural map is determined by its value at the empty path. -/
theorem yoneda_right_inv {a : α} {F : PathAction α} (η : ActionHom (yonedaAction a) F) :
    yonedaHom F (yonedaElement η) = η := by
  obtain ⟨app, natural⟩ := η
  have h : (fun x (p : Path α a x) => F.map p (app a (Path.nil a))) = app := by
    funext x p
    exact (natural p (Path.nil a)).symm
  show (⟨fun x (p : Path α a x) => F.map p (app a (Path.nil a)), _⟩ :
    ActionHom (yonedaAction a) F) = ⟨app, natural⟩
  congr 1

-- ============================================================
-- §12  Rewrite Rule Translation as Functor
-- ============================================================

structure RewriteTranslation (α β : Type) where
  translate : α → β
  ruleMap : {a b : α} → Step α a b → Step β (translate a) (translate b)

noncomputable def RewriteTranslation.toFunctor (T : RewriteTranslation α β) :
    PathFunctor α β where
  mapObj := T.translate
  mapStep := T.ruleMap

/-- Theorem 33 -/
theorem translation_preserves_comp (T : RewriteTranslation α β)
    (p : Path α a b) (q : Path α b c) :
    T.toFunctor.mapPath (Path.trans p q) =
    Path.trans (T.toFunctor.mapPath p) (T.toFunctor.mapPath q) :=
  functor_preserves_trans T.toFunctor p q

/-- Theorem 34 -/
theorem translation_preserves_id (T : RewriteTranslation α β) (a : α) :
    T.toFunctor.mapPath (Path.nil a) = Path.nil (T.translate a) := rfl

-- ============================================================
-- §13  Enriched Hom: 2-cells between Paths
-- ============================================================

structure Cell2 {α : Type} {a b : α} (p q : Path α a b) where
  eq : p = q

/-- Theorem 35 -/
noncomputable def Cell2.id (p : Path α a b) : Cell2 p p := ⟨rfl⟩

/-- Theorem 36 -/
noncomputable def Cell2.vcomp {p q r : Path α a b}
    (σ : Cell2 p q) (τ : Cell2 q r) : Cell2 p r :=
  ⟨σ.eq.trans τ.eq⟩

/-- Theorem 37 -/
noncomputable def Cell2.vinv {p q : Path α a b} (σ : Cell2 p q) : Cell2 q p :=
  ⟨σ.eq.symm⟩

/-- Theorem 38: Horizontal composition via congrArg on trans. -/
theorem cell2_hcomp {p₁ p₂ : Path α a b} {q₁ q₂ : Path α b c}
    (σ : Cell2 p₁ p₂) (τ : Cell2 q₁ q₂) :
    Cell2 (Path.trans p₁ q₁) (Path.trans p₂ q₂) :=
  ⟨by rw [σ.eq, τ.eq]⟩

/-- Theorem 39 -/
theorem cell2_vcomp_assoc {p q r s : Path α a b}
    (σ : Cell2 p q) (τ : Cell2 q r) (υ : Cell2 r s) :
    Cell2.vcomp (Cell2.vcomp σ τ) υ = Cell2.vcomp σ (Cell2.vcomp τ υ) := by
  cases σ; cases τ; cases υ; rfl

-- ============================================================
-- §14  Congruence and Transport
-- ============================================================

/-- Theorem 40 -/
theorem congrArg_length_trans (p : Path α a b) (q q' : Path α b c)
    (h : q = q') :
    (Path.trans p q).length = (Path.trans p q').length := by
  rw [h]

/-- Theorem 41 -/
theorem transport_path_endpoint {a b b' : α} (h : b = b')
    (p : Path α a b) :
    (h ▸ p : Path α a b').length = p.length := by
  subst h; rfl

/-- Theorem 42 -/
theorem congrArg_functor_map (F : PathFunctor α β)
    {p q : Path α a b} (h : p = q) :
    F.mapPath p = F.mapPath q := by
  rw [h]

-- ============================================================
-- §15  Coherence and Interchange
-- ============================================================

/-- Theorem 43: Interchange law for 2-cells. -/
theorem interchange {p₁ : Path α a b} {q₁ : Path α b c}
    {r₁ : Path α a b} {s₁ : Path α b c}
    {p₂ : Path α a b} {q₂ : Path α b c}
    (σp : Cell2 p₁ r₁) (σq : Cell2 q₁ s₁)
    (τp : Cell2 r₁ p₂) (τq : Cell2 s₁ q₂) :
    Cell2.vcomp (cell2_hcomp σp σq) (cell2_hcomp τp τq) =
    cell2_hcomp (Cell2.vcomp σp τp) (Cell2.vcomp σq τq) := by
  cases σp; cases σq; cases τp; cases τq; rfl

/-- Theorem 44: Four composable paths bracketed to the left and to the right agree. -/
theorem pentagon_coherence (p : Path α a b) (q : Path α b c)
    (r : Path α c d) (s : Path α d e) :
    Path.trans (Path.trans (Path.trans p q) r) s =
    Path.trans p (Path.trans q (Path.trans r s)) := by
  rw [trans_assoc, trans_assoc]

/-- Theorem 45: Triangle coherence. -/
theorem triangle_coherence (p : Path α a b) (q : Path α b c) :
    Path.trans (Path.trans p (Path.nil b)) q =
    Path.trans p q := by
  rw [trans_nil_right]

end CompPaths.CategoryOfPaths
