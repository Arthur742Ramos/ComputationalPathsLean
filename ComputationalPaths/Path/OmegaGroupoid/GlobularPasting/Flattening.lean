/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.GlobularPasting.Cut

/-!
# Flattening and the pasting monad

Horizontal compositions on iterated hom sets, evaluation of diagrams in them, and the monad of
pasting diagrams with its algebras.
-/

namespace ComputationalPaths.Path.OmegaFoundations

universe u v w u₁

namespace Pasting
namespace HorizontalComposition

/-- Compose all cells in a chain, from the right. -/
def fold {H : GlobularSet.{u}} (C : HorizontalComposition H) {n : Nat} {a b : H.Cell 0} :
    Chain (fun x y => (H.hom x y).Cell n) a b → (H.hom a b).Cell n
  | .nil a => C.unit n a
  | .cons e p => C.mul e (C.fold p)

theorem source_fold {H : GlobularSet.{u}} (C : HorizontalComposition H)
    {n : Nat} {a b : H.Cell 0} (p : Chain (fun x y => (H.hom x y).Cell (n + 1)) a b) :
    (H.hom a b).source (C.fold p) = C.fold (p.map (fun {x y} e => (H.hom x y).source e)) := by
  induction p with
  | nil a => exact C.source_unit n a
  | cons e p ih => exact (C.source_mul e (C.fold p)).trans (_root_.congrArg (C.mul _) ih)

theorem target_fold {H : GlobularSet.{u}} (C : HorizontalComposition H)
    {n : Nat} {a b : H.Cell 0} (p : Chain (fun x y => (H.hom x y).Cell (n + 1)) a b) :
    (H.hom a b).target (C.fold p) = C.fold (p.map (fun {x y} e => (H.hom x y).target e)) := by
  induction p with
  | nil a => exact C.target_unit n a
  | cons e p ih => exact (C.target_mul e (C.fold p)).trans (_root_.congrArg (C.mul _) ih)

end HorizontalComposition

/-- Primitive cartesian lifting extends to arbitrary finite horizontal chains.
The endpoints are retained even when the object map is not injective. -/
theorem CutOperations.Cartesian.fold_lift {G H : GlobularSet.{u}}
    {C : CutOperations G} {D : CutOperations H} {f : GlobularSet.Map G H}
    (K : CutOperations.Cartesian C D f) (L : C.Compatible) (M : D.Compatible)
    {n : Nat} {x y : H.Cell 0} (q : Chain (fun x y => (H.hom x y).Cell n) x y)
    (a b : G.Cell 0) (p : (G.hom a b).Cell n)
    (ha : f.app a = x) (hb : f.app b = y)
    (h : f.app p.val = ((D.horizontal M).fold q).val) :
    ∃ s : Chain (fun x y => (G.hom x y).Cell n) a b,
      (C.horizontal L).fold s = p ∧
      HEq (s.mapAlong (F := fun x y => (H.hom x y).Cell n)
        f.app (fun {x y} e => (f.hom x y).app e)) q := by
  induction q generalizing a b with
  | nil x =>
    obtain ⟨hab, hp, hx⟩ := K.horizontal_unit_lift a b p x h
    cases hab
    refine ⟨.nil a, Subtype.ext hp, ?_⟩
    cases ha
    rfl
  | @cons x z y e q ih =>
    cases ha
    cases hb
    obtain ⟨⟨c, r, t⟩, ⟨hc, hr, he, ht⟩, _⟩ :=
      K.horizontal_factor_lift a b p z e ((D.horizontal M).fold q) h
    obtain ⟨s, hs, hf⟩ := ih c b t hc rfl ht
    refine ⟨.cons r s, (_root_.congrArg ((C.horizontal L).mul r) hs).trans hr, ?_⟩
    cases hc
    have he' : (f.hom a c).app r = e := Subtype.ext he
    exact heq_of_eq (_root_.congrArg₂ Chain.cons he' (eq_of_heq hf))

/-- Concatenation is respected by the evaluator's fold whenever the actual
target operations satisfy their associativity and left-unit laws. -/
theorem CutOperations.fold_append {H : GlobularSet.{u}} {C : CutOperations H}
    (L : C.Compatible) (U : C.LeftUnital) (A : C.Associative) {n : Nat} {a b c : H.Cell 0}
    (p : Chain (fun x y => (H.hom x y).Cell n) a b)
    (q : Chain (fun x y => (H.hom x y).Cell n) b c) :
    (C.horizontal L).fold (p.append q) =
      (C.horizontal L).mul ((C.horizontal L).fold p) ((C.horizontal L).fold q) := by
  induction p with
  | nil => exact (C.horizontal_left_unit L U ((C.horizontal L).fold q)).symm
  | cons e p ih =>
    exact (_root_.congrArg ((C.horizontal L).mul e) (ih q)).trans
      (C.horizontal_assoc L A e ((C.horizontal L).fold p) ((C.horizontal L).fold q)).symm

/-- Interchange distributes a higher-cut composition through a horizontal
fold. All matching witnesses come from the supplied boundary-preserving
interpretation, for individual labels and for complete subchains. -/
theorem CutOperations.fold_zipOver {H : GlobularSet.{u}} (C : CutOperations H)
    (L : C.Compatible) (I : C.Interchange) (U : C.UnitIdempotent)
    {O : Type u} {E B : O → O → Type u} {n : Nat} (c : Cut n)
    (s t : {x y : O} → E x y → B x y)
    (op : {x y : O} → (e d : E x y) → s e = t d → E x y)
    (v : O → H.Cell 0) (f : {x y : O} → E x y → (H.hom (v x) (v y)).Cell n)
    (labelMatch : ∀ {x y} (e d : E x y), s e = t d →
      CutBoundary.target c (H.hom (v x) (v y)) (f e) =
      CutBoundary.source c (H.hom (v x) (v y)) (f d))
    (law : ∀ {x y} (e d : E x y) (he : s e = t d),
      f (op e d he) = (C.hom (v x) (v y)).compose c (f e) (f d) (labelMatch e d he))
    (foldMatch : ∀ {x y} (p q : Chain E x y), p.map s = q.map t →
      CutBoundary.target c (H.hom (v x) (v y)) ((C.horizontal L).fold (p.mapAlong v f)) =
        CutBoundary.source c (H.hom (v x) (v y)) ((C.horizontal L).fold (q.mapAlong v f)))
    {x y : O} (p q : Chain E x y) (h : p.map s = q.map t) :
    (C.horizontal L).fold ((Chain.zipOver s t op p q h).mapAlong v f) =
      (C.hom (v x) (v y)).compose c ((C.horizontal L).fold (p.mapAlong v f))
        ((C.horizontal L).fold (q.mapAlong v f)) (foldMatch p q h) := by
  induction p with
  | nil x =>
    cases q with
    | nil => exact (Subtype.ext (U (Cut.Below.bottom c) (v x) _)).symm
    | cons d q => cases h
  | @cons x z y e p ih =>
    cases q with
    | nil => cases h
    | @cons _ z' _ d q =>
      have hh := h
      simp only [Chain.map] at hh
      injection hh with hx hz hy he hp
      cases hz
      have he' := eq_of_heq he
      have hp' := eq_of_heq hp
      exact (_root_.congrArg₂ C.horizontalMul (law e d he') (ih q hp')).trans
        (C.horizontal_interchange I c (f e) (f d)
          ((C.horizontal L).fold (p.mapAlong (F := fun x y => (H.hom x y).Cell n) v f))
          ((C.horizontal L).fold (q.mapAlong (F := fun x y => (H.hom x y).Cell n) v f))
          (labelMatch e d he') (foldMatch p q hp')
          (foldMatch (.cons e p) (.cons d q) h)).symm

/-- Higher identities commute with the actual horizontal chain fold. -/
theorem CutOperations.fold_unit {H : GlobularSet.{u}} (C : CutOperations H) (L : C.Compatible)
    (U : C.UnitCompatible) {n : Nat} (c : Cut n) {a b : H.Cell 0}
    (p : Chain (fun x y => (H.hom x y).Cell c.height) a b) :
    (C.horizontal L).fold (p.map (fun {x y} e => (C.hom x y).unit c e)) =
      (C.hom a b).unit c ((C.horizontal L).fold p) := by
  induction p with
  | nil a => exact (C.horizontal_unit_unit U c a).symm
  | cons e p ih =>
    exact (_root_.congrArg (C.horizontalMul ((C.hom _ _).unit c e)) ih).trans
      (C.horizontal_unit_compose U c e ((C.horizontal L).fold p)).symm

theorem CutOperations.Preserves.fold {G H : GlobularSet.{u}}
    {C : CutOperations G} {D : CutOperations H} {f : GlobularSet.Map G H}
    (P : Preserves C D f) (L : C.Compatible) (M : D.Compatible)
    {n : Nat} {a b : G.Cell 0} (p : Chain (fun x y => (G.hom x y).Cell n) a b) :
    (f.hom a b).app ((C.horizontal L).fold p) =
      (D.horizontal M).fold (p.mapAlong f.app (fun {x y} e => (f.hom x y).app e)) := by
  induction p with
  | nil a => exact P.horizontal_unit n a
  | cons e p ih =>
    exact (P.horizontal_mul e ((C.horizontal L).fold p)).trans
      (_root_.congrArg (D.horizontalMul ((f.hom _ _).app e)) ih)

/-- A fold and its relabelled chain jointly determine the original chain.
No injectivity assumption on the object map is needed. -/
theorem CutOperations.Cartesian.fold_joint_injective {G H : GlobularSet.{u}}
    {C : CutOperations G} {D : CutOperations H} {f : GlobularSet.Map G H}
    (K : CutOperations.Cartesian C D f) (L : C.Compatible) (M : D.Compatible)
    {n : Nat} {a b : G.Cell 0} (p q : Chain (fun x y => (G.hom x y).Cell n) a b)
    (hc : (C.horizontal L).fold p = (C.horizontal L).fold q)
    (hm : p.mapAlong (F := fun x y => (H.hom x y).Cell n) f.app (fun {x y} e => (f.hom x y).app e) =
      q.mapAlong f.app (fun {x y} e => (f.hom x y).app e)) : p = q := by
  have valEq : ∀ {x y z w : H.Cell 0} (r : (H.hom x y).Cell n)
      (s : (H.hom z w).Cell n), x = z → y = w → HEq r s → r.val = s.val := by
    intro x y z w r s hx hy he
    cases hx
    cases hy
    exact _root_.congrArg Subtype.val (eq_of_heq he)
  have foldEq : ∀ {x y z w : H.Cell 0}
      (r : Chain (fun x y => (H.hom x y).Cell n) x y)
      (s : Chain (fun x y => (H.hom x y).Cell n) z w),
      x = z → y = w → HEq r s →
      ((D.horizontal M).fold r).val = ((D.horizontal M).fold s).val := by
    intro x y z w r s hx hy he
    cases hx
    cases hy
    exact _root_.congrArg (fun t => ((D.horizontal M).fold t).val) (eq_of_heq he)
  induction p with
  | nil a =>
    cases q with
    | nil => rfl
    | cons e q => cases hm
  | @cons a c b e p ih =>
    cases q with
    | nil => cases hm
    | @cons _ d _ g q =>
      have hh := Chain.cons_heq_components (D := fun x y => (H.hom x y).Cell n) ((f.hom a c).app e)
        (p.mapAlong (F := fun x y => (H.hom x y).Cell n) f.app (fun {x y} e => (f.hom x y).app e))
        ((f.hom a d).app g) (q.mapAlong (F := fun x y => (H.hom x y).Cell n)
          f.app (fun {x y} e => (f.hom x y).app e))
        rfl rfl (heq_of_eq hm)
      have he : f.app e.val = f.app g.val := valEq _ _ rfl hh.1 hh.2.1
      have ht : f.app ((C.horizontal L).fold p).val = f.app ((C.horizontal L).fold q).val :=
        (_root_.congrArg Subtype.val (K.toPreserves.fold L M p)).trans
          ((foldEq _ _ hh.1 rfl hh.2.2).trans
            (_root_.congrArg Subtype.val (K.toPreserves.fold L M q)).symm)
      obtain ⟨s, hs, hu⟩ := K.horizontal_factor_lift a b
        ((C.horizontal L).fold (.cons g q)) (f.app d)
        ((f.hom a d).app g) ((f.hom d b).app ((C.horizontal L).fold q))
        (_root_.congrArg Subtype.val (K.toPreserves.horizontal_mul g ((C.horizontal L).fold q)))
      have h₁ := hu ⟨c, e, (C.horizontal L).fold p⟩ ⟨hh.1, hc, he, ht⟩
      have h₂ := hu ⟨d, g, (C.horizontal L).fold q⟩ ⟨rfl, rfl, rfl, rfl⟩
      have hpair := h₁.trans h₂.symm
      have hcd := _root_.congrArg Sigma.fst hpair
      cases hcd
      have hp := eq_of_heq (Sigma.mk.inj hpair).2
      exact _root_.congrArg₂ Chain.cons (_root_.congrArg Prod.fst hp)
        (ih q (_root_.congrArg Prod.snd hp) (eq_of_heq hh.2.2))

/-- The horizontal fold square is a pullback, expressed by its unique-lift
property at every dimension and every fixed pair of source endpoints. -/
theorem CutOperations.Cartesian.fold_unique_lift {G H : GlobularSet.{u}}
    {C : CutOperations G} {D : CutOperations H} {f : GlobularSet.Map G H}
    (K : CutOperations.Cartesian C D f) (L : C.Compatible) (M : D.Compatible)
    {n : Nat} {a b : G.Cell 0} (p : (G.hom a b).Cell n)
    (q : Chain (fun x y => (H.hom x y).Cell n) (f.app a) (f.app b))
    (h : f.app p.val = ((D.horizontal M).fold q).val) :
    ∃! s : Chain (fun x y => (G.hom x y).Cell n) a b,
      (C.horizontal L).fold s = p ∧
      s.mapAlong f.app (fun {x y} e => (f.hom x y).app e) = q := by
  obtain ⟨s, hs, hf⟩ := K.fold_lift L M q a b p rfl rfl h
  refine ⟨s, ⟨hs, eq_of_heq hf⟩, ?_⟩
  intro t ht
  exact K.fold_joint_injective L M t s (ht.1.trans hs.symm)
    (ht.2.trans (eq_of_heq hf).symm)

/-- Evaluate every labelled pasting cell by dimension recursion, using the
target's operations in its actual iterated hom sets. The concrete pasting
target instantiation below supplies candidate multiplication. -/
def evaluate {H : GlobularSet.{u}} (C : RecursiveComposition H) :
    {n : Nat} → {G K : GlobularSet.{u}} → HomContext H K →
      GlobularSet.Map G K → Pasting n G → K.Cell n
  | 0, _, _, _, f, a => f.app a
  | n + 1, _, _, h, f, ⟨_a, _b, p⟩ =>
      ((C h).fold (p.mapAlong f.app (fun {x y} e =>
        evaluate C (n := n) (h.hom (f.app x) (f.app y)) (f.hom x y) e))).val

theorem evaluate_precompose {H : GlobularSet.{u}} (C : RecursiveComposition H)
    {n : Nat} {G K J : GlobularSet.{u}} (h : HomContext H J)
    (f : GlobularSet.Map K J) (g : GlobularSet.Map G K) (p : Pasting n G) :
    evaluate C h f (map g p) = evaluate C h (GlobularSet.Map.comp f g) p := by
  induction n generalizing G K J with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    apply _root_.congrArg (fun q => ((C h).fold q).val)
    refine (Chain.mapAlong_comp _ _ _ _ p).trans (Chain.mapAlong_congr _ _ _ ?_ p)
    intro x y e
    simp only [GlobularSet.Map.hom_comp]
    exact ih (h.hom (f.app (g.app x)) (f.app (g.app y))) (f.hom _ _) (g.hom x y) e

theorem evaluate_postcompose {H K : GlobularSet.{u}} (C : CutOperations H) (D : CutOperations K)
    (L : C.Compatible) (M : D.Compatible) {n : Nat} {G H' K' : GlobularSet.{u}}
    (h : HomContext H H') (k : HomContext K K') (g : GlobularSet.Map H' K')
    (P : CutOperations.Preserves (C.inContext h) (D.inContext k) g)
    (f : GlobularSet.Map G H') (p : Pasting n G) :
    g.app (evaluate (C.recursive L) h f p) =
      evaluate (D.recursive M) k (GlobularSet.Map.comp g f) p := by
  induction n generalizing G H' K' with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    refine (_root_.congrArg Subtype.val (P.fold (L.inContext h) (M.inContext k)
      (p.mapAlong f.app (fun {x y} e => evaluate (C.recursive L)
        (h.hom (f.app x) (f.app y)) (f.hom x y) e)))).trans ?_
    apply _root_.congrArg (fun q => (((D.inContext k).horizontal (M.inContext k)).fold q).val)
    refine (Chain.mapAlong_comp _ _ _ _ p).trans (Chain.mapAlong_congr _ _ _ ?_ p)
    intro x y e
    simp only [GlobularSet.Map.hom_comp]
    exact ih (h.hom (f.app x) (f.app y)) (k.hom (g.app (f.app x)) (g.app (f.app y)))
      (g.hom (f.app x) (f.app y)) (P.hom (f.app x) (f.app y)) (f.hom x y) e

/-- Evaluation preserves zero-boundary composition in every dimension and
every hom context. Matching in the target is explicit and proof-irrelevant. -/
theorem evaluate_horizontal {H : GlobularSet.{u}} (C : CutOperations H) (L : C.Compatible)
    (U : C.LeftUnital) (A : C.Associative) {G K : GlobularSet.{u}} (h : HomContext H K)
    (f : GlobularSet.Map G K) {n : Nat} {a b c : G.Cell 0}
    (p : Horizontal n G a b) (q : Horizontal n G b c)
    (ht : CutBoundary.target (.bottom : Cut (n + 1)) K (evaluate (C.recursive L) h f (pack p)) =
      CutBoundary.source (.bottom : Cut (n + 1)) K (evaluate (C.recursive L) h f (pack q))) :
    evaluate (C.recursive L) h f (pack (p.append q)) =
      (C.inContext h).compose .bottom (evaluate (C.recursive L) h f (pack p))
        (evaluate (C.recursive L) h f (pack q)) ht := by
  change (((C.inContext h).horizontal (L.inContext h)).fold
    ((p.append q).mapAlong f.app (fun {x y} e => evaluate (C.recursive L)
      (h.hom (f.app x) (f.app y)) (f.hom x y) e))).val = _
  exact (_root_.congrArg (fun r => (((C.inContext h).horizontal (L.inContext h)).fold r).val)
    (Chain.mapAlong_append _ _ p q)).trans
      (_root_.congrArg Subtype.val (CutOperations.fold_append (L.inContext h)
        (CutOperations.LeftUnital.inContext U h) (CutOperations.Associative.inContext A h) _ _))

theorem source_evaluate {H : GlobularSet.{u}} (C : RecursiveComposition H)
    {n : Nat} {G K : GlobularSet.{u}} (h : HomContext H K) (f : GlobularSet.Map G K)
    (p : Pasting (n + 1) G) :
    K.source (evaluate C h f p) = evaluate C h f (source p) := by
  induction n generalizing G K with
  | zero =>
    rcases p with ⟨a, b, p⟩
    exact ((C h).fold (p.mapAlong f.app (fun {x y} e =>
      evaluate C (h.hom (f.app x) (f.app y)) (f.hom x y) e))).property.1
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    change ((K.hom (f.app a) (f.app b)).source ((C h).fold _)).val = _
    rw [HorizontalComposition.source_fold]
    apply _root_.congrArg (fun q => ((C h).fold q).val)
    exact Chain.mapAlong_natural _ _ _ _ _ (fun {x y} e =>
      ih (h.hom (f.app x) (f.app y)) (f.hom x y) e) p

theorem target_evaluate {H : GlobularSet.{u}} (C : RecursiveComposition H)
    {n : Nat} {G K : GlobularSet.{u}} (h : HomContext H K) (f : GlobularSet.Map G K)
    (p : Pasting (n + 1) G) :
    K.target (evaluate C h f p) = evaluate C h f (target p) := by
  induction n generalizing G K with
  | zero =>
    rcases p with ⟨a, b, p⟩
    exact ((C h).fold (p.mapAlong f.app (fun {x y} e =>
      evaluate C (h.hom (f.app x) (f.app y)) (f.hom x y) e))).property.2
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    change ((K.hom (f.app a) (f.app b)).target ((C h).fold _)).val = _
    rw [HorizontalComposition.target_fold]
    apply _root_.congrArg (fun q => ((C h).fold q).val)
    exact Chain.mapAlong_natural _ _ _ _ _ (fun {x y} e =>
      ih (h.hom (f.app x) (f.app y)) (f.hom x y) e) p

/-- Evaluation of labelled diagrams, as a globular map. -/
def evaluateGlobular {H : GlobularSet.{u}} (C : RecursiveComposition H)
    {G K : GlobularSet.{u}} (h : HomContext H K) (f : GlobularSet.Map G K) :
    GlobularSet.Map (globular G) K where
  app := evaluate C h f
  source_app := source_evaluate C h f
  target_app := target_evaluate C h f

/-- Identity-labelled evaluation exposes the genuine hom-context fold. -/
theorem evaluate_pack_id {H : GlobularSet.{u}} (C : RecursiveComposition H)
    {G : GlobularSet.{u}} (h : HomContext H G) {n : Nat} {a b : G.Cell 0}
    (p : Horizontal n G a b) :
    evaluate C h (GlobularSet.Map.id G) (pack p) =
      ((C h).fold (p.map (fun {x y} e =>
        evaluate C (h.hom x y) (GlobularSet.Map.id (G.hom x y)) e))).val := by
  change ((C h).fold (p.mapAlong (fun x => x) _)).val = _
  simp only [GlobularSet.Map.hom_id]
  exact _root_.congrArg (fun q => ((C h).fold q).val)
    (Chain.mapAlong_identity_vertices
      (fun {x y} e => evaluate C (h.hom x y) (GlobularSet.Map.id (G.hom x y)) e) p)

/-- Cartesian primitive operations lift recursively labelled diagrams
through the actual evaluator, in every finite iterated hom context. -/
theorem evaluate_lift {G₀ H₀ : GlobularSet.{u}} (C : CutOperations G₀) (D : CutOperations H₀)
    (L : C.Compatible) (M : D.Compatible) {n : Nat} {G H : GlobularSet.{u}}
    (g : HomContext G₀ G) (h : HomContext H₀ H) (f : GlobularSet.Map G H)
    (K : CutOperations.Cartesian (C.inContext g) (D.inContext h) f)
    (p : G.Cell n) (q : Pasting n H)
    (hp : f.app p = evaluate (D.recursive M) h (GlobularSet.Map.id H) q) :
    ∃ r : Pasting n G,
      evaluate (C.recursive L) g (GlobularSet.Map.id G) r = p ∧ map f r = q := by
  induction n generalizing G H with
  | zero => exact ⟨p, rfl, hp⟩
  | succ n ih =>
    rcases q with ⟨x, y, q⟩
    let a := G.sourceZero p
    let b := G.targetZero p
    let p' : (G.hom a b).Cell n := ⟨p, rfl, rfl⟩
    let j := fun {x y : H.Cell 0} (e : Pasting n (H.hom x y)) =>
      evaluate (D.recursive M) (h.hom x y) (GlobularSet.Map.id (H.hom x y)) e
    have hp' : f.app p = (((D.inContext h).horizontal (M.inContext h)).fold (q.map j)).val :=
      hp.trans (evaluate_pack_id (D.recursive M) h q)
    have ha : f.app a = x := (f.sourceZero p).symm.trans
      ((_root_.congrArg H.sourceZero hp').trans
        ((((D.inContext h).horizontal (M.inContext h)).fold (q.map j)).property.1))
    have hb : f.app b = y := (f.targetZero p).symm.trans
      ((_root_.congrArg H.targetZero hp').trans
        ((((D.inContext h).horizontal (M.inContext h)).fold (q.map j)).property.2))
    obtain ⟨s, hs, hf⟩ := K.fold_lift (L.inContext g) (M.inContext h) (q.map j) a b p' ha hb hp'
    obtain ⟨r, hr, hq⟩ := Chain.lift_mapAlong_square
      (E := fun x y => (G.hom x y).Cell n) (R := fun x y => Pasting n (G.hom x y))
      (F := fun x y => (H.hom x y).Cell n) (D := fun x y => Pasting n (H.hom x y))
      f.app (fun {x y} e => (f.hom x y).app e) j
      (fun {x y} e => evaluate (C.recursive L) (g.hom x y) (GlobularSet.Map.id (G.hom x y)) e)
      (fun {x y} e => map (f.hom x y) e) (by
        intro u v x y e d hx hy he
        cases hx
        cases hy
        obtain ⟨r, hr, hd⟩ := ih (g.hom u v) (h.hom (f.app u) (f.app v))
          (f.hom u v) (K.hom u v) e d (eq_of_heq he)
        exact ⟨r, hr, heq_of_eq hd⟩) s q ha hb hf
    refine ⟨pack r, ?_, Chain.packed_eq_of_heq _ _ ha hb hq⟩
    exact (evaluate_pack_id (C.recursive L) g r).trans
      ((_root_.congrArg (fun t => (((C.inContext g).horizontal (L.inContext g)).fold t).val)
        hr).trans
        (_root_.congrArg Subtype.val hs))

/-- Naturality of identity-labelled evaluation in arbitrary hom contexts. -/
theorem evaluate_map_id {G₀ H₀ : GlobularSet.{u}} (C : CutOperations G₀) (D : CutOperations H₀)
    (L : C.Compatible) (M : D.Compatible) {n : Nat} {G H : GlobularSet.{u}}
    (g : HomContext G₀ G) (h : HomContext H₀ H) (f : GlobularSet.Map G H)
    (P : CutOperations.Preserves (C.inContext g) (D.inContext h) f) (p : Pasting n G) :
    f.app (evaluate (C.recursive L) g (GlobularSet.Map.id G) p) =
      evaluate (D.recursive M) h (GlobularSet.Map.id H) (map f p) := by
  exact (evaluate_postcompose C D L M g h f P (GlobularSet.Map.id G) p).trans
    (evaluate_precompose (D.recursive M) h (GlobularSet.Map.id H) f p).symm

/-- Evaluation and relabelling jointly determine every recursively labelled
pasting, not merely its unlabelled shape or its folded value. -/
theorem evaluate_joint_injective {G₀ H₀ : GlobularSet.{u}}
    (C : CutOperations G₀) (D : CutOperations H₀) (L : C.Compatible) (M : D.Compatible)
    {n : Nat} {G H : GlobularSet.{u}} (g : HomContext G₀ G) (h : HomContext H₀ H)
    (f : GlobularSet.Map G H) (K : CutOperations.Cartesian (C.inContext g) (D.inContext h) f)
    (p q : Pasting n G)
    (he : evaluate (C.recursive L) g (GlobularSet.Map.id G) p =
      evaluate (C.recursive L) g (GlobularSet.Map.id G) q)
    (hm : map f p = map f q) : p = q := by
  induction n generalizing G H with
  | zero => exact he
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    let j := fun {x y : G.Cell 0} (e : Pasting n (G.hom x y)) =>
      evaluate (C.recursive L) (g.hom x y) (GlobularSet.Map.id (G.hom x y)) e
    have he' : (((C.inContext g).horizontal (L.inContext g)).fold (p.map j)).val =
        (((C.inContext g).horizontal (L.inContext g)).fold (q.map j)).val :=
      (evaluate_pack_id (C.recursive L) g p).symm.trans
        (he.trans (evaluate_pack_id (C.recursive L) g q))
    have ha : a = c :=
      (((C.inContext g).horizontal (L.inContext g)).fold (p.map j)).property.1.symm.trans
      ((_root_.congrArg G.sourceZero he').trans
        (((C.inContext g).horizontal (L.inContext g)).fold (q.map j)).property.1)
    have hb : b = d :=
      (((C.inContext g).horizontal (L.inContext g)).fold (p.map j)).property.2.symm.trans
      ((_root_.congrArg G.targetZero he').trans
        (((C.inContext g).horizontal (L.inContext g)).fold (q.map j)).property.2)
    cases ha
    cases hb
    have hm' := eq_of_heq (Chain.packed_eq_heq _ _ hm)
    let k := fun {x y : H.Cell 0} (e : Pasting n (H.hom x y)) =>
      evaluate (D.recursive M) (h.hom x y) (GlobularSet.Map.id (H.hom x y)) e
    have law : ∀ {x y} (e : Pasting n (G.hom x y)),
        (f.hom x y).app (j e) = k (map (f.hom x y) e) := fun {x y} e =>
      evaluate_map_id C D L M (g.hom x y) (h.hom (f.app x) (f.app y))
        (f.hom x y) (K.toPreserves.hom x y) e
    have hmj : (p.map j).mapAlong (F := fun x y => (H.hom x y).Cell n)
        f.app (fun {x y} e => (f.hom x y).app e) =
        (q.map j).mapAlong f.app (fun {x y} e => (f.hom x y).app e) :=
      (Chain.mapAlong_natural (F := fun x y => Pasting n (H.hom x y))
        (K := fun x y => (H.hom x y).Cell n) f.app j k (fun {x y} e => map (f.hom x y) e)
        (fun {x y} e => (f.hom x y).app e) (fun e => (law e).symm) p).symm.trans
        ((_root_.congrArg (fun t => t.map k) hm').trans
          (Chain.mapAlong_natural (F := fun x y => Pasting n (H.hom x y))
            (K := fun x y => (H.hom x y).Cell n) f.app j k (fun {x y} e => map (f.hom x y) e)
            (fun {x y} e => (f.hom x y).app e) (fun e => (law e).symm) q))
    have hj := K.fold_joint_injective (L.inContext g) (M.inContext h)
      (p.map j) (q.map j) (Subtype.ext he') hmj
    apply _root_.congrArg pack
    exact Chain.mapAlong_joint_injective (F := fun x y => (G.hom x y).Cell n)
      (D := fun x y => Pasting n (H.hom x y)) (fun x => x) f.app j
      (fun {x y} e => map (f.hom x y) e) (fun _ _ hx _ => hx)
      (fun {x y} e d he hd => ih (g.hom x y) (h.hom (f.app x) (f.app y))
        (f.hom x y) (K.hom x y) e d he hd) p q
      ((Chain.mapAlong_identity_vertices j p).trans
        (hj.trans (Chain.mapAlong_identity_vertices j q).symm)) hm'

/-- Unique recursive evaluation lifts: the full cellwise pullback property,
uniform in the dimension and in the genuine iterated hom contexts. -/
theorem evaluate_unique_lift {G₀ H₀ : GlobularSet.{u}}
    (C : CutOperations G₀) (D : CutOperations H₀) (L : C.Compatible) (M : D.Compatible)
    {n : Nat} {G H : GlobularSet.{u}} (g : HomContext G₀ G) (h : HomContext H₀ H)
    (f : GlobularSet.Map G H) (K : CutOperations.Cartesian (C.inContext g) (D.inContext h) f)
    (p : G.Cell n) (q : Pasting n H)
    (hp : f.app p = evaluate (D.recursive M) h (GlobularSet.Map.id H) q) :
    ∃! r : Pasting n G,
      evaluate (C.recursive L) g (GlobularSet.Map.id G) r = p ∧ map f r = q := by
  obtain ⟨r, hr, hq⟩ := evaluate_lift C D L M g h f K p q hp
  refine ⟨r, ⟨hr, hq⟩, ?_⟩
  intro s hs
  exact evaluate_joint_injective C D L M g h f K s r
    (hs.1.trans hr.symm) (hs.2.trans hq.symm)

/-- A globular interpretation supplies canonical cut matching from the
actual matching of its labelled diagrams. -/
theorem map_cut_composable {G H : GlobularSet.{u}} (f : GlobularSet.Map (globular G) H)
    {n : Nat} (c : Cut n) (p q : Pasting n G) (h : cutTarget c p = cutSource c q) :
    CutBoundary.target c H (f.app p) = CutBoundary.source c H (f.app q) :=
  (CutBoundary.target_map c f p).trans
    ((_root_.congrArg f.app ((canonical_target_eq_cutTarget c p).trans
      (h.trans (canonical_source_eq_cutSource c q).symm))).trans
        (CutBoundary.source_map c f q).symm)

/-- Evaluation preserves composition at every cut, not only the horizontal
axis. Higher cuts use interchange and the checked empty-chain identity law. -/
theorem evaluate_cutCompose {H : GlobularSet.{u}} (C : CutOperations H) (L : C.Compatible)
    (U : C.LeftUnital) (A : C.Associative) (I : C.Interchange) (J : C.UnitIdempotent)
    {n : Nat} (c : Cut n) {G K : GlobularSet.{u}} (h : HomContext H K) (f : GlobularSet.Map G K)
    (p q : Pasting n G) (hpq : cutTarget c p = cutSource c q)
    (h' : CutBoundary.target c K (evaluate (C.recursive L) h f p) =
      CutBoundary.source c K (evaluate (C.recursive L) h f q)) :
    evaluate (C.recursive L) h f (cutCompose c p q hpq) =
      (C.inContext h).compose c (evaluate (C.recursive L) h f p)
      (evaluate (C.recursive L) h f q) h' := by
  induction c generalizing G K with
  | bottom =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨c, d, q⟩
    change b = c at hpq
    cases hpq
    exact evaluate_horizontal C L U A h f p q h'
  | @lift n c ih =>
    rcases p with ⟨a, b, p⟩
    rcases q with ⟨d, e, q⟩
    have ha : a = d := _root_.congrArg Sigma.fst hpq
    have hb : b = e := _root_.congrArg (fun z => z.2.1) hpq
    cases ha
    cases hb
    have hp : p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e) :=
      eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hpq).2)).2
    let ev : {x y : G.Cell 0} → Pasting n (G.hom x y) → (K.hom (f.app x) (f.app y)).Cell n :=
      fun {x y} e => evaluate (C.recursive L) (h.hom (f.app x) (f.app y)) (f.hom x y) e
    have hm : ∀ {x y : G.Cell 0} (e d : Pasting n (G.hom x y)), cutTarget c e = cutSource c d →
        CutBoundary.target c (K.hom (f.app x) (f.app y)) (ev e) =
          CutBoundary.source c (K.hom (f.app x) (f.app y)) (ev d) := by
      intro x y e d hed
      exact map_cut_composable (evaluateGlobular (C.recursive L)
        (h.hom (f.app x) (f.app y)) (f.hom x y)) c e d hed
    have hf : ∀ {x y : G.Cell 0} (p q : Horizontal n G x y),
        p.map (fun e => cutTarget c e) = q.map (fun e => cutSource c e) →
        CutBoundary.target c (K.hom (f.app x) (f.app y))
          (((C.inContext h).horizontal (L.inContext h)).fold (p.mapAlong f.app ev)) =
        CutBoundary.source c (K.hom (f.app x) (f.app y))
          (((C.inContext h).horizontal (L.inContext h)).fold (q.mapAlong f.app ev)) := by
      intro x y p q hpq
      apply Subtype.ext
      exact (CutBoundary.target_hom c K _).symm.trans
        ((map_cut_composable (evaluateGlobular (C.recursive L) h f) (.lift c) (pack p) (pack q)
          (_root_.congrArg pack hpq)).trans (CutBoundary.source_hom c K _))
    exact _root_.congrArg Subtype.val (CutOperations.fold_zipOver (C.inContext h) (L.inContext h)
      (CutOperations.Interchange.inContext I h) (CutOperations.UnitIdempotent.inContext J h) c
      (fun e => cutTarget c e) (fun e => cutSource c e) (fun e d he => cutCompose c e d he)
      f.app ev hm (fun {x y} e d he => ih (h.hom (f.app x) (f.app y))
        (f.hom x y) e d he (hm e d he))
      hf p q hp)

/-- Evaluation preserves identities at every cut. The proof uses the actual
cross-dimensional identity laws, including the empty-chain case. -/
theorem evaluate_cutUnit {H : GlobularSet.{u}} (C : CutOperations H) (L : C.Compatible)
    (U : C.UnitCompatible) {n : Nat} (c : Cut n) {G K : GlobularSet.{u}}
    (h : HomContext H K) (f : GlobularSet.Map G K) (p : Pasting c.height G) :
    evaluate (C.recursive L) h f (cutUnit c p) =
      (C.inContext h).unit c (evaluate (C.recursive L) h f p) := by
  induction c generalizing G K with
  | bottom => rfl
  | @lift n c ih =>
    rcases p with ⟨a, b, p⟩
    let ev : {m : Nat} → {x y : G.Cell 0} → Pasting m (G.hom x y) →
        (K.hom (f.app x) (f.app y)).Cell m :=
      fun {m x y} e => evaluate (C.recursive L) (h.hom (f.app x) (f.app y)) (f.hom x y) e
    have he : ∀ {x y : G.Cell 0} (e : Pasting c.height (G.hom x y)),
        ev (cutUnit c e) = ((C.inContext h).hom (f.app x) (f.app y)).unit c (ev e) := by
      intro x y e
      exact ih (h.hom (f.app x) (f.app y)) (f.hom x y) e
    change (((C.inContext h).horizontal (L.inContext h)).fold
      ((p.map (fun e => cutUnit c e)).mapAlong f.app (fun e => ev e))).val = _
    exact (_root_.congrArg (fun q => (((C.inContext h).horizontal (L.inContext h)).fold q).val)
      (Chain.mapAlong_natural f.app (fun e => cutUnit c e)
        (fun {x y} e => ((C.inContext h).hom x y).unit c e)
        (fun e => ev e) (fun e => ev e) (fun e => (he e).symm) p).symm).trans
      (_root_.congrArg Subtype.val (CutOperations.fold_unit (C.inContext h) (L.inContext h)
        (CutOperations.UnitCompatible.inContext U h) c
        (p.mapAlong f.app (fun e => ev e))))

/-- Flatten genuinely nested labelled pasting diagrams in every dimension.
This is the candidate monad multiplication as an actual globular map;
its naturality and monad equations are separate proof obligations. -/
noncomputable def flattenGlobular (G : GlobularSet.{u}) :
    GlobularSet.Map (globular (globular G)) (globular G) :=
  evaluateGlobular (recursiveComposition G) .root (GlobularSet.Map.id (globular G))

/-- Relabelling commutes with the implemented all-dimensional flattening. -/
theorem flatten_natural {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    {n : Nat} (p : Pasting n (globular G)) :
    map f ((flattenGlobular G).app (n := n) p) =
      (flattenGlobular H).app (n := n) (map (mapGlobular f) p) := by
  have hpost := evaluate_postcompose (cutOperations G) (cutOperations H)
    (cutOperations_compatible G) (cutOperations_compatible H) .root .root
    (mapGlobular f) (mapGlobular_preserves f) (GlobularSet.Map.id (globular G)) p
  have hpre := evaluate_precompose (recursiveComposition H) .root
    (GlobularSet.Map.id (globular H)) (mapGlobular f) p
  have he : GlobularSet.Map.comp (mapGlobular f) (GlobularSet.Map.id (globular G)) =
      GlobularSet.Map.comp (GlobularSet.Map.id (globular H)) (mapGlobular f) := by
    apply GlobularSet.Map.ext
    intro m c
    rfl
  exact hpost.trans ((_root_.congrArg (fun g => evaluate (recursiveComposition H) .root g p)
    he).trans hpre.symm)

/-- Every naturality square of the implemented multiplication is cartesian.
The unique lift retains the entire nested labelling in arbitrary dimension. -/
theorem flatten_cartesian {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    {n : Nat} (p : Pasting n G) (q : Pasting n (globular H))
    (h : map f p = (flattenGlobular H).app (n := n) q) :
    ∃! r : Pasting n (globular G),
      (flattenGlobular G).app (n := n) r = p ∧ map (mapGlobular f) r = q :=
  evaluate_unique_lift (cutOperations G) (cutOperations H)
    (cutOperations_compatible G) (cutOperations_compatible H) .root .root
    (mapGlobular f) (mapGlobular_cartesian f) p q h

/-- Multiplication naturality has the full unique globular cone lift.
Cellwise uniqueness forces compatibility with both adjacent boundaries. -/
theorem flatten_globular_pullback {G H X : GlobularSet.{u}}
    (f : GlobularSet.Map G H) (p : GlobularSet.Map X (globular G))
    (q : GlobularSet.Map X (globular (globular H)))
    (h : GlobularSet.Map.comp (mapGlobular f) p =
      GlobularSet.Map.comp (flattenGlobular H) q) :
    ∃! d : GlobularSet.Map X (globular (globular G)),
      GlobularSet.Map.comp (flattenGlobular G) d = p ∧
      GlobularSet.Map.comp (mapGlobular (mapGlobular f)) d = q := by
  have liftExists (n : Nat) (x : X.Cell n) := flatten_cartesian f (p.app x) (q.app x)
    (_root_.congrArg (fun k : GlobularSet.Map X (globular H) => k.app x) h)
  let d {n : Nat} (x : X.Cell n) := (liftExists n x).choose
  have hd {n : Nat} (x : X.Cell n) :
      (flattenGlobular G).app (d x) = p.app x ∧ map (mapGlobular f) (d x) = q.app x :=
    (liftExists n x).choose_spec.1
  let D : GlobularSet.Map X (globular (globular G)) := {
    app := d
    source_app := fun x => (liftExists _ (X.source x)).choose_spec.2 (source (d x)) ⟨
      ((flattenGlobular G).source_app (d x)).symm.trans
        ((_root_.congrArg source (hd x).1).trans (p.source_app x)),
      ((mapGlobular (mapGlobular f)).source_app (d x)).symm.trans
        ((_root_.congrArg source (hd x).2).trans (q.source_app x))⟩
    target_app := fun x => (liftExists _ (X.target x)).choose_spec.2 (target (d x)) ⟨
      ((flattenGlobular G).target_app (d x)).symm.trans
        ((_root_.congrArg target (hd x).1).trans (p.target_app x)),
      ((mapGlobular (mapGlobular f)).target_app (d x)).symm.trans
        ((_root_.congrArg target (hd x).2).trans (q.target_app x))⟩ }
  refine ⟨D, ⟨?_, ?_⟩, ?_⟩
  · apply GlobularSet.Map.ext
    intro n x
    exact (hd x).1
  · apply GlobularSet.Map.ext
    intro n x
    exact (hd x).2
  · intro e he
    apply GlobularSet.Map.ext
    intro n x
    exact (liftExists n x).choose_spec.2 (e.app x) ⟨
      _root_.congrArg (fun k : GlobularSet.Map X (globular G) => k.app x) he.1,
      _root_.congrArg (fun k : GlobularSet.Map X (globular (globular H)) => k.app x) he.2⟩

/-- Concrete flattening preserves horizontal concatenation of nested
diagrams at every dimension. This is the zero-cut case of preservation. -/
theorem flatten_horizontal {G : GlobularSet.{u}} {n : Nat} {a b c : (globular G).Cell 0}
    (p : Horizontal n (globular G) a b) (q : Horizontal n (globular G) b c)
    (h : cutTarget (.bottom : Cut (n + 1)) ((flattenGlobular G).app (n := n + 1) (pack p)) =
      cutSource (.bottom : Cut (n + 1)) ((flattenGlobular G).app (n := n + 1) (pack q))) :
    (flattenGlobular G).app (n := n + 1) (pack (p.append q)) =
      cutCompose .bottom ((flattenGlobular G).app (n := n + 1) (pack p))
        ((flattenGlobular G).app (n := n + 1) (pack q)) h :=
  evaluate_horizontal (cutOperations G) (cutOperations_compatible G)
    (cutOperations_leftUnital G) (cutOperations_associative G) .root
      (GlobularSet.Map.id (globular G)) p q
    ((canonical_target_eq_cutTarget _ _).trans (h.trans (canonical_source_eq_cutSource _ _).symm))

theorem flatten_cutCompose_bottom {G : GlobularSet.{u}} {n : Nat}
    (p q : Pasting (n + 1) (globular G))
    (h : cutTarget (.bottom : Cut (n + 1)) p = cutSource .bottom q)
    (h' : cutTarget .bottom ((flattenGlobular G).app (n := n + 1) p) =
      cutSource .bottom ((flattenGlobular G).app (n := n + 1) q)) :
    (flattenGlobular G).app (n := n + 1) (cutCompose .bottom p q h) =
      cutCompose .bottom ((flattenGlobular G).app (n := n + 1) p)
        ((flattenGlobular G).app (n := n + 1) q) h' := by
  rcases p with ⟨a, b, p⟩
  rcases q with ⟨c, d, q⟩
  change b = c at h
  cases h
  exact flatten_horizontal p q h'

/-- The concrete multiplication preserves composition along every cut of
every dimension, using the actual labelled diagrams on both sides. -/
theorem flatten_cutCompose {G : GlobularSet.{u}} {n : Nat} (c : Cut n)
    (p q : Pasting n (globular G)) (h : cutTarget c p = cutSource c q)
    (h' : cutTarget c ((flattenGlobular G).app (n := n) p) =
      cutSource c ((flattenGlobular G).app (n := n) q)) :
    (flattenGlobular G).app (n := n) (cutCompose c p q h) =
      cutCompose c ((flattenGlobular G).app (n := n) p) ((flattenGlobular G).app (n := n) q) h' :=
  evaluate_cutCompose (cutOperations G) (cutOperations_compatible G) (cutOperations_leftUnital G)
    (cutOperations_associative G) (cutOperations_interchange G) (cutOperations_unitIdempotent G)
    c .root (GlobularSet.Map.id (globular G)) p q h
    ((canonical_target_eq_cutTarget c _).trans (h'.trans (canonical_source_eq_cutSource c _).symm))

theorem flatten_cutUnit {G : GlobularSet.{u}} {n : Nat} (c : Cut n)
    (p : Pasting c.height (globular G)) :
    (flattenGlobular G).app (n := n) (cutUnit c p) =
      cutUnit c ((flattenGlobular G).app (n := c.height) p) :=
  evaluate_cutUnit (cutOperations G) (cutOperations_compatible G) (cutOperations_unitCompatible G)
    c .root (GlobularSet.Map.id (globular G)) p

/-- The implemented multiplication preserves all cut compositions and
identities; this is the strict-operation preservation needed for associativity. -/
theorem flatten_preserves (G : GlobularSet.{u}) :
    CutOperations.Preserves (cutOperations (globular G)) (cutOperations G) (flattenGlobular G) where
  compose c p q _h _h' := flatten_cutCompose c p q _ _
  unit c p := flatten_cutUnit c p

/-- Associativity of the actual all-dimensional multiplication on triply
nested labelled diagrams. Both sides evaluate the same original labels. -/
theorem flatten_assoc (G : GlobularSet.{u}) {n : Nat} (p : Pasting n (globular (globular G))) :
    (flattenGlobular G).app (n := n) ((flattenGlobular (globular G)).app (n := n) p) =
      (flattenGlobular G).app (n := n) (map (flattenGlobular G) p) := by
  have hpost := evaluate_postcompose (cutOperations (globular G)) (cutOperations G)
    (cutOperations_compatible (globular G)) (cutOperations_compatible G) .root .root
    (flattenGlobular G) (flatten_preserves G) (GlobularSet.Map.id (globular (globular G))) p
  have hpre := evaluate_precompose (recursiveComposition G) .root
    (GlobularSet.Map.id (globular G)) (flattenGlobular G) p
  have he : GlobularSet.Map.comp (flattenGlobular G) (GlobularSet.Map.id (globular (globular G))) =
      GlobularSet.Map.comp (GlobularSet.Map.id (globular G)) (flattenGlobular G) := by
    apply GlobularSet.Map.ext
    intro m c
    rfl
  exact hpost.trans ((_root_.congrArg (fun f => evaluate (recursiveComposition G) .root f p)
    he).trans hpre.symm)

/-- Candidate multiplication is now a natural transformation, not just an
objectwise family of boundary-preserving maps. The remaining monad equations
are still separate obligations. -/
noncomputable def flattenNatTrans :
    CategoryTheory.NatTrans (pastingFunctor.comp pastingFunctor) pastingFunctor where
  app := flattenGlobular
  naturality {X Y} f := by
    apply GlobularSet.Map.ext
    intro n p
    exact (flatten_natural f p).symm

/-- Evaluation extends the original labelling whenever each target hom
context has a right unit. The labels are recovered exactly, not quotiented. -/
theorem evaluate_singleton {H : GlobularSet.{u}} (C : RecursiveComposition H)
    (unitLaw : ∀ {K : GlobularSet.{u}} (h : HomContext H K) {n a b}
      (p : (K.hom a b).Cell n), (C h).mul p ((C h).unit n b) = p)
    {n : Nat} {G K : GlobularSet.{u}} (h : HomContext H K) (f : GlobularSet.Map G K)
    (c : G.Cell n) : evaluate C h f (singleton c) = f.app c := by
  induction n generalizing G K with
  | zero => rfl
  | succ n ih =>
    let d : (G.hom (G.sourceZero c) (G.targetZero c)).Cell n := ⟨c, rfl, rfl⟩
    change ((C h).mul
      (evaluate C (h.hom (f.app (G.sourceZero c)) (f.app (G.targetZero c)))
        (f.hom _ _) (singleton d)) ((C h).unit n (f.app (G.targetZero c)))).val = _
    rw [ih, unitLaw]
    rfl

/-- The first multiplication unit equation holds on every pasting diagram,
retaining all labels and empty chains exactly. -/
theorem flatten_singleton {G : GlobularSet.{u}} {n : Nat} (p : Pasting n G) :
    (flattenGlobular G).app (singleton (G := globular G) p) = p :=
  evaluate_singleton (recursiveComposition G)
    (fun {_K} h {n a b} p => recursiveComposition_right_unit G h (n := n) (a := a) (b := b) p)
    .root (GlobularSet.Map.id (globular G)) p

/-- Expose the existing horizontal chain as a cell of the genuine hom
globular set of pasting diagrams. -/
def packFibre {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : Horizontal n G a b) : ((globular G).hom a b).Cell n :=
  ⟨pack p, sourceZero_pack p, targetZero_pack p⟩

/-- Read a diagram with ends `a` and `b` as a chain from `a` to `b`. -/
def unpackFibre {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : ((globular G).hom a b).Cell n) : Horizontal n G a b := by
  rcases p with ⟨⟨c, d, p⟩, hc, hd⟩
  have ha : c = a := (sourceZero_pack p).symm.trans hc
  have hb : d = b := (targetZero_pack p).symm.trans hd
  cases ha
  cases hb
  exact p

theorem pack_unpackFibre {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : ((globular G).hom a b).Cell n) : packFibre (unpackFibre p) = p := by
  rcases p with ⟨⟨c, d, p⟩, hc, hd⟩
  have ha : c = a := (sourceZero_pack p).symm.trans hc
  have hb : d = b := (targetZero_pack p).symm.trans hd
  cases ha
  cases hb
  rfl

theorem unpack_packFibre {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : Horizontal n G a b) : unpackFibre (packFibre p) = p := by
  have h := _root_.congrArg Subtype.val (pack_unpackFibre (packFibre p))
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2

/-- Relabelling an actual hom cell relabels its unpacked horizontal chain,
including all intermediate vertices. -/
theorem unpackFibre_map_hom {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    {n : Nat} {a b : G.Cell 0} (p : ((globular G).hom a b).Cell n) :
    unpackFibre (((mapGlobular f).hom a b).app p) =
      (unpackFibre p).mapAlong f.app (fun {x y} e => map (f.hom x y) e) := by
  obtain ⟨p, rfl⟩ : ∃ p', packFibre p' = p := ⟨unpackFibre p, pack_unpackFibre p⟩
  have hm : ((mapGlobular f).hom a b).app (packFibre p) =
      packFibre (p.mapAlong f.app (fun {x y} e => map (f.hom x y) e)) := Subtype.ext rfl
  exact (_root_.congrArg unpackFibre hm).trans
    ((unpack_packFibre _).trans
      (_root_.congrArg (fun q : Horizontal n G a b =>
        q.mapAlong (F := fun x y => Pasting n (H.hom x y)) f.app (fun {x y} e => map (f.hom x y) e))
        (unpack_packFibre p).symm))

theorem source_packFibre {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : Horizontal (n + 1) G a b) :
    ((globular G).hom a b).source (packFibre p) = packFibre (p.map (fun e => source e)) :=
  Subtype.ext rfl

theorem target_packFibre {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : Horizontal (n + 1) G a b) :
    ((globular G).hom a b).target (packFibre p) = packFibre (p.map (fun e => target e)) :=
  Subtype.ext rfl

/-- The evaluator's horizontal operations instantiated on the actual pasting
carrier. Nested hom contexts still require the higher-cut operations. -/
def horizontalComposition (G : GlobularSet.{u}) : HorizontalComposition (globular G) where
  unit n a := packFibre (n := n) (.nil a)
  mul p q := packFibre ((unpackFibre p).append (unpackFibre q))
  source_unit _ _ := Subtype.ext rfl
  target_unit _ _ := Subtype.ext rfl
  source_mul {n a b c} p q := by
    change G.Cell 0 at a b c
    obtain ⟨p, rfl⟩ : ∃ p', packFibre p' = p := ⟨unpackFibre p, pack_unpackFibre p⟩
    obtain ⟨q, rfl⟩ : ∃ q', packFibre q' = q := ⟨unpackFibre q, pack_unpackFibre q⟩
    simp only [unpack_packFibre, source_packFibre]
    exact _root_.congrArg packFibre (Chain.map_append _ p q)
  target_mul {n a b c} p q := by
    change G.Cell 0 at a b c
    obtain ⟨p, rfl⟩ : ∃ p', packFibre p' = p := ⟨unpackFibre p, pack_unpackFibre p⟩
    obtain ⟨q, rfl⟩ : ∃ q', packFibre q' = q := ⟨unpackFibre q, pack_unpackFibre q⟩
    simp only [unpack_packFibre, target_packFibre]
    exact _root_.congrArg packFibre (Chain.map_append _ p q)

theorem horizontalComposition_right_unit {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : ((globular G).hom a b).Cell n) :
    (horizontalComposition G).mul p ((horizontalComposition G).unit n b) = p := by
  change packFibre ((unpackFibre p).append (unpackFibre (packFibre (.nil b)))) = p
  rw [unpack_packFibre, Chain.append_nil, pack_unpackFibre]

/-- On actual chains of pasting diagrams the evaluator's fold is precisely
endpoint-preserving chain substitution, at every dimension. -/
theorem horizontalComposition_fold {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : Chain (fun x y => Horizontal n G x y) a b) :
    (horizontalComposition G).fold (p.map (fun e => packFibre e)) =
      packFibre (p.bind (fun e => e)) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change (horizontalComposition G).mul (packFibre e)
      ((horizontalComposition G).fold (p.map (fun e => packFibre e))) = _
    rw [ih]
    change packFibre ((unpackFibre (packFibre e)).append
      (unpackFibre (packFibre (p.bind (fun e => e))))) = _
    rw [unpack_packFibre, unpack_packFibre]
    rfl

/-- The actual recursive evaluator, not just the auxiliary horizontal
structure, substitutes a chain for each horizontal segment. -/
theorem recursive_fold_pack {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : Chain (fun x y => Horizontal n G x y) a b) :
    (recursiveComposition G .root).fold (p.map (fun e => packFibre e)) =
      packFibre (p.bind (fun e => e)) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change (cutOperations G).horizontalMul (packFibre e)
      ((recursiveComposition G .root).fold (p.map (fun e => packFibre e))) = _
    rw [ih]
    rfl

theorem recursive_fold_unpack {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : Chain (fun x y => ((globular G).hom x y).Cell n) a b) :
    (recursiveComposition G .root).fold p =
      packFibre ((p.map (fun e => unpackFibre e)).bind (fun e => e)) := by
  have hp : (p.map (fun e => unpackFibre e)).map (fun e => packFibre e) = p :=
    (Chain.map_map _ _ p).trans
      ((Chain.map_congr _ (fun e => e) (fun e => pack_unpackFibre e) p).trans (Chain.map_id p))
  exact (_root_.congrArg (fun q => (recursiveComposition G .root).fold q) hp).symm.trans
    (recursive_fold_pack (G := G) (n := n) (p.map (fun e => unpackFibre e)))

/-- The hom-context evaluator used by the implemented multiplication.
Its domain is the actual hom of the pasting globular set, not a substituted
hom-pasting carrier. -/
noncomputable def flattenHom (G : GlobularSet.{u}) (a b : G.Cell 0) :
    GlobularSet.Map (globular ((globular G).hom a b)) ((globular G).hom a b) :=
  evaluateGlobular (recursiveComposition G) ((HomContext.root (H := globular G)).hom a b)
    (GlobularSet.Map.id ((globular G).hom a b))

theorem flattenHom_natural {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (a b : G.Cell 0) {n : Nat} (p : Pasting n ((globular G).hom a b)) :
    ((mapGlobular f).hom a b).app ((flattenHom G a b).app p) =
      (flattenHom H (f.app a) (f.app b)).app (map ((mapGlobular f).hom a b) p) := by
  let g := (mapGlobular f).hom a b
  have hpost := evaluate_postcompose (cutOperations G) (cutOperations H)
    (cutOperations_compatible G) (cutOperations_compatible H)
    ((HomContext.root (H := globular G)).hom a b)
    ((HomContext.root (H := globular H)).hom (f.app a) (f.app b))
    g ((mapGlobular_preserves f).hom a b) (GlobularSet.Map.id ((globular G).hom a b)) p
  have hpre := evaluate_precompose (recursiveComposition H)
    ((HomContext.root (H := globular H)).hom (f.app a) (f.app b))
    (GlobularSet.Map.id ((globular H).hom (f.app a) (f.app b))) g p
  have he : GlobularSet.Map.comp g (GlobularSet.Map.id ((globular G).hom a b)) =
      GlobularSet.Map.comp (GlobularSet.Map.id ((globular H).hom (f.app a) (f.app b))) g := by
    apply GlobularSet.Map.ext
    intro m c
    rfl
  exact hpost.trans ((_root_.congrArg (fun k => evaluate (recursiveComposition H)
    ((HomContext.root (H := globular H)).hom (f.app a) (f.app b)) k p) he).trans hpre.symm)

theorem flattenHom_segments_natural {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (a b : G.Cell 0) {n : Nat} (p : Pasting n ((globular G).hom a b)) :
    unpackFibre ((flattenHom H (f.app a) (f.app b)).app (map ((mapGlobular f).hom a b) p)) =
      (unpackFibre ((flattenHom G a b).app p)).mapAlong f.app
        (fun {x y} e => map (f.hom x y) e) :=
  (_root_.congrArg unpackFibre (flattenHom_natural f a b p)).symm.trans
    (unpackFibre_map_hom f ((flattenHom G a b).app p))

/-- Exact segmentation formula for globular multiplication in every
positive dimension. Each segment is the genuine evaluated hom label. -/
theorem flatten_horizontal_segments {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : Chain (fun x y => Pasting n ((globular G).hom x y)) a b) :
    (flattenGlobular G).app (n := n + 1) (pack p) =
      pack ((p.map (fun {x y} e => unpackFibre ((flattenHom G x y).app e))).bind (fun e => e)) := by
  have he : p.mapAlong (fun x => x) (fun {x y} e =>
      evaluate (recursiveComposition G) ((HomContext.root (H := globular G)).hom x y)
        ((GlobularSet.Map.id (globular G)).hom x y) e) =
      p.map (fun {x y} e => (flattenHom G x y).app e) := by
    refine (Chain.mapAlong_identity_vertices _ p).trans ?_
    apply Chain.map_congr
    intro x y e
    rw [GlobularSet.Map.hom_id]
    rfl
  exact (_root_.congrArg (fun q => ((recursiveComposition G .root).fold q).val) he).trans
    ((_root_.congrArg Subtype.val (recursive_fold_unpack (G := G) (n := n)
    (p.map (fun {x y} e => (flattenHom G x y).app e)))).trans
      (_root_.congrArg (fun q : Chain (fun x y => Horizontal n G x y) a b => pack
        (q.bind (fun e => e)))
        (Chain.map_map (fun {x y} e => (flattenHom G x y).app e) (fun e => unpackFibre e) p)))

/-- Include a pasting diagram in one hom set as a single horizontal edge
of the original pasting carrier. Its labels are retained literally. -/
def homPastingInclusion (G : GlobularSet.{u}) (a b : G.Cell 0) :
    GlobularSet.Map (globular (G.hom a b)) ((globular G).hom a b) where
  app p := packFibre (Chain.single p)
  source_app _ := Subtype.ext rfl
  target_app _ := Subtype.ext rfl

theorem homPastingInclusion_preserves (G : GlobularSet.{u}) (a b : G.Cell 0) :
    CutOperations.Preserves (cutOperations (G.hom a b)) ((cutOperations G).hom a b)
      (homPastingInclusion G a b) where
  compose _c _p _q _h _h' := Subtype.ext rfl
  unit _c _p := Subtype.ext rfl

theorem homPastingInclusion_injective (G : GlobularSet.{u}) (a b : G.Cell 0) (n : Nat) :
    Function.Injective ((homPastingInclusion G a b).app (n := n)) := by
  intro p q h
  have he := _root_.congrArg (fun c => unpackFibre c) h
  change unpackFibre (packFibre (Chain.single p)) = unpackFibre (packFibre (Chain.single q)) at he
  rw [unpack_packFibre, unpack_packFibre] at he
  injection he

theorem homPastingInclusion_natural {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (a b : G.Cell 0) :
    GlobularSet.Map.comp ((mapGlobular f).hom a b) (homPastingInclusion G a b) =
      GlobularSet.Map.comp (homPastingInclusion H (f.app a) (f.app b))
      (mapGlobular (f.hom a b)) := by
  apply GlobularSet.Map.ext
  intro n p
  exact Subtype.ext rfl

/-- The hom evaluator is the restriction of the implemented multiplication
along the single-horizontal-segment inclusion. It is not an independent
replacement multiplication on a different hom carrier. -/
theorem flattenHom_factor (G : GlobularSet.{u}) (a b : G.Cell 0) :
    GlobularSet.Map.comp ((flattenGlobular G).hom a b)
      (homPastingInclusion (globular G) a b) = flattenHom G a b := by
  apply GlobularSet.Map.ext
  intro n p
  apply Subtype.ext
  have hp := flatten_horizontal_segments (G := G) (n := n) (Chain.single p)
  have hs := Chain.bind_single (fun e => e) (unpackFibre ((flattenHom G a b).app p))
  exact hp.trans ((_root_.congrArg pack hs).trans
    (_root_.congrArg Subtype.val (pack_unpackFibre ((flattenHom G a b).app p))))

/-- Exact hom-evaluation lifting obligation. Both the output cell and the
nested relabelled diagram are prescribed; arbitrary hom fillers do not
satisfy this condition. -/
def HomFlattenCartesianAt {G H : GlobularSet.{u}} (f : GlobularSet.Map G H)
    (n : Nat) : Prop :=
  ∀ (a b : G.Cell 0) (p : ((globular G).hom a b).Cell n)
    (q : Pasting n ((globular H).hom (f.app a) (f.app b))),
    ((mapGlobular f).hom a b).app p = (flattenHom H (f.app a) (f.app b)).app q →
    ∃! r : Pasting n ((globular G).hom a b),
      (flattenHom G a b).app r = p ∧ map ((mapGlobular f).hom a b) r = q

/-- The zero-dimensional hom evaluator is identity on the actual cells;
the first hom-lifting boundary case therefore has a unique literal lift. -/
theorem homFlattenCartesianAt_zero {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) :
    HomFlattenCartesianAt f 0 := by
  intro a b p q h
  refine ⟨p, ⟨rfl, h⟩, ?_⟩
  intro r hr
  exact hr.1

/-- Every dimension of the actual hom evaluator has unique lifts. -/
theorem homFlattenCartesianAt {G H : GlobularSet.{u}} (f : GlobularSet.Map G H) (n : Nat) :
    HomFlattenCartesianAt f n := by
  intro a b p q h
  exact evaluate_unique_lift (cutOperations G) (cutOperations H)
    (cutOperations_compatible G) (cutOperations_compatible H)
    ((HomContext.root (H := globular G)).hom a b)
    ((HomContext.root (H := globular H)).hom (f.app a) (f.app b))
    ((mapGlobular f).hom a b) ((mapGlobular_cartesian f).hom a b) p q h

/-- The native singleton inclusion factors through the actual hom-pasting
inclusion; this is an equation of globular maps, including all boundaries. -/
theorem singleton_hom_factor (G : GlobularSet.{u}) (a b : G.Cell 0) :
    (singletonGlobular G).hom a b =
      GlobularSet.Map.comp (homPastingInclusion G a b) (singletonGlobular (G.hom a b)) := by
  apply GlobularSet.Map.ext
  intro n p
  apply Subtype.ext
  exact (singleton_of_hom G p).symm

/-- The concrete recursive evaluator folds a chain of single horizontal
edges back to that same chain, including the empty chain. -/
theorem recursive_fold_single {G : GlobularSet.{u}} {n : Nat} {a b : G.Cell 0}
    (p : Horizontal n G a b) :
    (recursiveComposition G .root).fold (p.map (fun {x y} e => (homPastingInclusion G x y).app e)) =
      packFibre p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change (cutOperations G).horizontalMul (homPastingInclusion G _ _ |>.app e)
      ((recursiveComposition G .root).fold
        (p.map (fun {x y} e => (homPastingInclusion G x y).app e))) = _
    rw [ih]
    rfl

/-- Evaluation of the generating-cell inclusion recovers every labelled
pasting diagram. The recursive step uses the actual hom-pasting inclusion,
not an identification of different raw cell types. -/
theorem evaluate_singletonLabels {G : GlobularSet.{u}} {n : Nat} (p : Pasting n G) :
    evaluate (recursiveComposition G) .root (singletonGlobular G) p = p := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨a, b, p⟩
    have he : ∀ {x y : G.Cell 0} (e : Pasting n (G.hom x y)),
        evaluate (recursiveComposition G) ((HomContext.root (H := globular G)).hom x y)
          ((singletonGlobular G).hom x y) e =
          (homPastingInclusion G x y).app e := by
      intro x y e
      have ht := evaluate_postcompose (cutOperations (G.hom x y)) (cutOperations G)
        (cutOperations_compatible (G.hom x y)) (cutOperations_compatible G)
        .root ((HomContext.root (H := globular G)).hom x y) (homPastingInclusion G x y)
        (homPastingInclusion_preserves G x y) (singletonGlobular (G.hom x y)) e
      exact (_root_.congrArg (fun f => evaluate (recursiveComposition G)
        ((HomContext.root (H := globular G)).hom x y) f e)
        (singleton_hom_factor G x y)).trans
          (ht.symm.trans (_root_.congrArg (fun z => (homPastingInclusion G x y).app z) (ih e)))
    change ((recursiveComposition G .root).fold
      (p.mapAlong (fun x => x) (fun {x y} e => evaluate (recursiveComposition G)
        ((HomContext.root (H := globular G)).hom x y) ((singletonGlobular G).hom x y) e))).val =
          pack p
    exact (_root_.congrArg (fun q => ((recursiveComposition G .root).fold q).val)
      ((Chain.mapAlong_congr _ _ _ (fun e => he e) p).trans
        (Chain.mapAlong_identity_vertices _ p))).trans
          (_root_.congrArg Subtype.val (recursive_fold_single p))

/-- A map preserving all cut operations is recovered by evaluating its
restriction to generating cells. This holds in every dimension. -/
theorem preserves_recovered {G H : GlobularSet.{u}} (C : CutOperations H)
    (L : C.Compatible) (f : GlobularSet.Map (globular G) H)
    (P : CutOperations.Preserves (cutOperations G) C f)
    {n : Nat} (p : Pasting n G) :
    f.app p = evaluate (C.recursive L) .root
      (GlobularSet.Map.comp f (singletonGlobular G)) p := by
  have hp := evaluate_postcompose (cutOperations G) C
    (cutOperations_compatible G) L .root .root f P (singletonGlobular G) p
  exact (_root_.congrArg (fun z => f.app z) (evaluate_singletonLabels p)).symm.trans hp

/-- Composition-preserving maps out of labelled pastings are uniquely
determined by their values on the original globular generators. -/
theorem preserves_ext {G H : GlobularSet.{u}} (C : CutOperations H)
    (L : C.Compatible) (f g : GlobularSet.Map (globular G) H)
    (P : CutOperations.Preserves (cutOperations G) C f)
    (Q : CutOperations.Preserves (cutOperations G) C g)
    (h : GlobularSet.Map.comp f (singletonGlobular G) =
      GlobularSet.Map.comp g (singletonGlobular G)) : f = g := by
  apply GlobularSet.Map.ext
  intro n p
  exact (preserves_recovered C L f P p).trans
    ((_root_.congrArg (fun k => evaluate (C.recursive L) .root k p) h).trans
      (preserves_recovered C L g Q p).symm)

/-- The recursive extension preserves all cut operations, including the
iterated identities at every lower-dimensional boundary. -/
theorem evaluateGlobular_preserves {G H : GlobularSet.{u}} (C : CutOperations H)
    (L : C.Compatible) (U : C.LeftUnital) (A : C.Associative)
    (I : C.Interchange) (J : C.UnitIdempotent) (V : C.UnitCompatible)
    (f : GlobularSet.Map G H) :
    CutOperations.Preserves (cutOperations G) C
      (evaluateGlobular (C.recursive L) .root f) where
  compose c p q _h _h' := evaluate_cutCompose C L U A I J c .root f p q _ _
  unit c p := evaluate_cutUnit C L V c .root f p

/-- Evaluation extends the given labels exactly. -/
theorem evaluateGlobular_extends {G H : GlobularSet.{u}} (C : CutOperations H)
    (L : C.Compatible) (R : C.RightUnital) (f : GlobularSet.Map G H) :
    GlobularSet.Map.comp (evaluateGlobular (C.recursive L) .root f)
      (singletonGlobular G) = f := by
  apply GlobularSet.Map.ext
  intro n p
  exact evaluate_singleton (C.recursive L)
    (fun {K} h {n a b} q => CutOperations.horizontal_right_unit
      (L.inContext h) (R.inContext h) (n := n) (a := a) (b := b) q)
    .root f p

/-- The precise algebraic universal property of labelled pastings for
targets with the stated cut laws. Identification with a standard presentation
of strict omega-categories is a separate comparison obligation. -/
theorem existsUnique_preserving_extension {G H : GlobularSet.{u}} (C : CutOperations H)
    (L : C.Compatible) (U : C.LeftUnital) (R : C.RightUnital) (A : C.Associative)
    (I : C.Interchange) (J : C.UnitIdempotent) (V : C.UnitCompatible)
    (f : GlobularSet.Map G H) :
    ∃! g : GlobularSet.Map (globular G) H,
      CutOperations.Preserves (cutOperations G) C g ∧
      GlobularSet.Map.comp g (singletonGlobular G) = f := by
  refine ⟨evaluateGlobular (C.recursive L) .root f,
    ⟨evaluateGlobular_preserves C L U A I J V f, evaluateGlobular_extends C L R f⟩, ?_⟩
  intro g hg
  exact preserves_ext C L g _ hg.1 (evaluateGlobular_preserves C L U A I J V f)
    (hg.2.trans (evaluateGlobular_extends C L R f).symm)

/-- The second multiplication unit equation: replacing every generating
label by a singleton, then flattening, retains the entire original diagram. -/
theorem flatten_map_singleton {G : GlobularSet.{u}} {n : Nat} (p : Pasting n G) :
    (flattenGlobular G).app (n := n) (map (singletonGlobular G) p) = p := by
  have hp := evaluate_precompose (recursiveComposition G) .root
    (GlobularSet.Map.id (globular G)) (singletonGlobular G) p
  have he : GlobularSet.Map.comp (GlobularSet.Map.id (globular G)) (singletonGlobular G) =
      singletonGlobular G := by
    apply GlobularSet.Map.ext
    intro n c
    rfl
  exact hp.trans ((_root_.congrArg (fun f => evaluate (recursiveComposition G) .root f p) he).trans
    (evaluate_singletonLabels p))

/-- The unit of the pasting monad: a cell is sent to the diagram that it labels alone. -/
def singletonNatTrans :
    CategoryTheory.NatTrans (CategoryTheory.Functor.id GlobularSet.{u}) pastingFunctor where
  app := singletonGlobular
  naturality {_X _Y} f := (singleton_natural f).symm

/-- First unit law as an equation of actual globular maps. -/
theorem flatten_unit_left (G : GlobularSet.{u}) :
    GlobularSet.Map.comp (flattenGlobular G) (singletonGlobular (globular G)) =
      GlobularSet.Map.id (globular G) := by
  apply GlobularSet.Map.ext
  intro n p
  exact flatten_singleton p

/-- Second unit law as an equation of actual globular maps. -/
theorem flatten_unit_right (G : GlobularSet.{u}) :
    GlobularSet.Map.comp (flattenGlobular G) (mapGlobular (singletonGlobular G)) =
      GlobularSet.Map.id (globular G) := by
  apply GlobularSet.Map.ext
  intro n p
  exact flatten_map_singleton p

/-- The labelled-pasting endofunctor with its verified natural unit,
natural flattening, and all three monad equations. This does not itself
establish the free strict-category universal property or an operadic action. -/
noncomputable def pastingMonad : CategoryTheory.Monad GlobularSet.{u} where
  toFunctor := pastingFunctor
  η := singletonNatTrans
  μ := flattenNatTrans
  assoc G := by
    apply GlobularSet.Map.ext
    intro n p
    exact (flatten_assoc G p).symm
  left_unit G := flatten_unit_left G
  right_unit G := flatten_unit_right G

/-- Evaluating a nested diagram agrees with first evaluating its labels.
This is the algebra multiplication law for the actual pasting monad. -/
theorem evaluate_multiplication {H : GlobularSet.{u}} (C : CutOperations H)
    (L : C.Compatible) (U : C.LeftUnital) (A : C.Associative)
    (I : C.Interchange) (J : C.UnitIdempotent) (V : C.UnitCompatible)
    {n : Nat} (p : Pasting n (globular H)) :
    (evaluateGlobular (C.recursive L) .root (GlobularSet.Map.id H)).app
      ((flattenGlobular H).app p) =
    (evaluateGlobular (C.recursive L) .root (GlobularSet.Map.id H)).app
      (map (evaluateGlobular (C.recursive L) .root (GlobularSet.Map.id H)) p) := by
  let e := evaluateGlobular (C.recursive L) .root (GlobularSet.Map.id H)
  have hpost := evaluate_postcompose (cutOperations H) C
    (cutOperations_compatible H) L .root .root e
    (evaluateGlobular_preserves C L U A I J V (GlobularSet.Map.id H))
    (GlobularSet.Map.id (globular H)) p
  have hpre := evaluate_precompose (C.recursive L) .root (GlobularSet.Map.id H) e p
  have he : GlobularSet.Map.comp e (GlobularSet.Map.id (globular H)) =
      GlobularSet.Map.comp (GlobularSet.Map.id H) e := by
    apply GlobularSet.Map.ext
    intro m c
    rfl
  exact hpost.trans ((_root_.congrArg (fun f => evaluate (C.recursive L) .root f p) he).trans
    hpre.symm)

/-- A map preserving cut operations intertwines the evaluation actions.
Thus the bridge respects morphisms, not just the underlying objects. -/
theorem preserves_evaluation {H K : GlobularSet.{u}}
    (C : CutOperations H) (D : CutOperations K) (L : C.Compatible) (M : D.Compatible)
    (f : GlobularSet.Map H K) (P : CutOperations.Preserves C D f)
    {n : Nat} (p : Pasting n H) :
    f.app (evaluate (C.recursive L) .root (GlobularSet.Map.id H) p) =
      evaluate (D.recursive M) .root (GlobularSet.Map.id K) (map f p) := by
  have hpost := evaluate_postcompose C D L M .root .root f P (GlobularSet.Map.id H) p
  have hpre := evaluate_precompose (D.recursive M) .root (GlobularSet.Map.id K) f p
  have he : GlobularSet.Map.comp f (GlobularSet.Map.id H) =
      GlobularSet.Map.comp (GlobularSet.Map.id K) f := by
    apply GlobularSet.Map.ext
    intro m c
    rfl
  exact hpost.trans ((_root_.congrArg (fun g => evaluate (D.recursive M) .root g p) he).trans
    hpre.symm)

/-- Every target satisfying the explicit strict cut laws gives an actual
Eilenberg-Moore algebra. No weak operadic action is asserted by this bridge. -/
noncomputable def cutOperationsAlgebra {H : GlobularSet.{u}} (C : CutOperations H)
    (L : C.Compatible) (U : C.LeftUnital) (R : C.RightUnital) (A : C.Associative)
    (I : C.Interchange) (J : C.UnitIdempotent) (V : C.UnitCompatible) :
    CategoryTheory.Monad.Algebra pastingMonad where
  A := H
  a := evaluateGlobular (C.recursive L) .root (GlobularSet.Map.id H)
  unit := evaluateGlobular_extends C L R (GlobularSet.Map.id H)
  assoc := by
    apply GlobularSet.Map.ext
    intro n p
    exact evaluate_multiplication C L U A I J V p

end Pasting
end ComputationalPaths.Path.OmegaFoundations
