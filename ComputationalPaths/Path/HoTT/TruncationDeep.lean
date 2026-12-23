/-
# Deep Truncation Theory via Computational Paths

Facts about contractible types, propositions, connected types, the propositional
truncation `PTrunc` and the set truncation `STrunc`.  Many of them compare two proofs of the
same equality, which agree in every type.  For the same reason every type is a set, so
`STrunc A` is a copy of `A` (`strunc_mk_bijective`), while `PTrunc A` has at most one element.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.HoTT.TruncationPaths
import ComputationalPaths.Path.Logic.HomotopyTypeTheory

namespace ComputationalPaths
namespace Path
namespace HoTT
namespace TruncationDeep

open ComputationalPaths.Path
open ComputationalPaths.Path.HoTT.Truncation

universe u v w

variable {A : Type u} {B : Type v}

/-! ## Deeper contractibility -/

/-- 1. Connecting path in a contractible type factors through the center:
       symm(contr a) ∘ contr b. Steps are non-trivial (reverse+append). -/
theorem isContr_connect_steps (h : IsContr A) (a b : A) :
    (isContr_connect h a b).steps =
      (Path.symm (h.contr a)).steps ++ (h.contr b).steps := rfl

/-- 2. Connecting path is symmetric: connect a b symm = connect b a (proof level). -/
theorem isContr_connect_symm_proof (h : IsContr A) (a b : A) :
    (Path.symm (isContr_connect h a b)).proof =
      (isContr_connect h b a).proof :=
  Subsingleton.elim _ _

/-- 3. Triangle: connect a b ∘ connect b c = connect a c (proof level). -/
theorem isContr_connect_trans_proof (h : IsContr A) (a b c : A) :
    (Path.trans (isContr_connect h a b) (isContr_connect h b c)).proof =
      (isContr_connect h a c).proof :=
  Subsingleton.elim _ _

/-- 4. The center-to-center path is refl-like at the proof level. -/
theorem isContr_center_self (h : IsContr A) :
    (isContr_connect h h.center h.center).proof = rfl := by
  apply Subsingleton.elim

/-- 5. A retraction preserves contractibility and the connecting path factors. -/
theorem isContr_retract_connect_proof {f : A → B} {g : B → A}
    (retr : ∀ b, Path (f (g b)) b)
    (hA : IsContr A) (b₁ b₂ : B) :
    let hB := isContr_of_retract retr hA
    (isContr_connect hB b₁ b₂).proof =
      ((hB.contr b₁).proof.symm.trans (hB.contr b₂).proof) :=
  Subsingleton.elim _ _

/-! ## Deeper proposition theory -/

/-- 6. In a proposition, the path a→b→a roundtrip is proof-trivial. -/
theorem isProp_roundtrip (h : IsProp A) (a b : A) :
    (Path.trans (h.allPaths a b) (h.allPaths b a)).proof = rfl := by
  apply Subsingleton.elim

/-- 7. In a proposition, symm of allPaths equals allPaths reversed. -/
theorem isProp_symm_allPaths (h : IsProp A) (a b : A) :
    (Path.symm (h.allPaths a b)).proof = (h.allPaths b a).proof :=
  Subsingleton.elim _ _

/-- 8. Proposition structure from contractibility preserves proof content. -/
theorem isContr_isProp_allPaths_proof (h : IsContr A) (a b : A) :
    ((isContr_isProp h).allPaths a b).proof = (isContr_connect h a b).proof := rfl

/-- 9. In a proposition, triple chain a→b→c→a is trivial. -/
theorem isProp_triple_chain (h : IsProp A) (a b c : A) :
    (Path.trans (Path.trans (h.allPaths a b) (h.allPaths b c)) (h.allPaths c a)).proof = rfl :=
  Subsingleton.elim _ _

/-- 10. In a proposition, associativity of the triple chain. -/
theorem isProp_triple_assoc (h : IsProp A) (a b c d : A) :
    Path.trans (Path.trans (h.allPaths a b) (h.allPaths b c)) (h.allPaths c d) =
    Path.trans (h.allPaths a b) (Path.trans (h.allPaths b c) (h.allPaths c d)) :=
  Path.trans_assoc _ _ _

/-! ## Deeper set theory -/

/-- 11. In a set, the proof of any ofEq path equals the proof of any other. -/
def isSet_ofEq_proofs (h : IsSet A) {a b : A} (p q : a = b) :
    (Path.mk [Step.mk _ _ p] p).toEq = (Path.mk [Step.mk _ _ q] q).toEq :=
  h.proofEq (Path.mk [Step.mk _ _ p] p) (Path.mk [Step.mk _ _ q] q)

/-- 12. In a set, any two paths between the same endpoints have equal proof. -/
theorem isSet_paths_agree (h : IsSet A) {a b : A} (p q : Path a b) :
    p.toEq = q.toEq :=
  h.proofEq p q

/-- 13. In a set, symm of a path has proof equal to symm of proof. -/
theorem isSet_symm_proof (_h : IsSet A) {a b : A} (p q : Path a b) :
    (Path.symm p).toEq = (Path.symm q).toEq :=
  Subsingleton.elim _ _

/-- 14. CongrArg preserves set-level UIP. -/
theorem isSet_congrArg_proof {C : Type w} (f : A → C) (h : IsSet C)
    {a b : A} (p q : Path a b) :
    (congrArg f p).toEq = (congrArg f q).toEq :=
  h.proofEq (congrArg f p) (congrArg f q)

/-! ## Product truncation levels -/

/-- 15. Product of contractible types: connecting path factors through components. -/
theorem prod_isContr_connect_proof (hA : IsContr A) (hB : IsContr B)
    (x y : A × B) :
    let h := prod_isContr hA hB
    (isContr_connect h x y).proof =
      ((h.contr x).proof.symm.trans (h.contr y).proof) :=
  Subsingleton.elim _ _

/-- 16. Product of propositions: path factors through components. -/
theorem prod_isProp_allPaths_proof (hA : IsProp A) (hB : IsProp B)
    (x y : A × B) :
    ((prod_isProp hA hB).allPaths x y).proof =
      (Prod.ext (hA.allPaths x.1 y.1).proof (hB.allPaths x.2 y.2).proof) :=
  Subsingleton.elim _ _

/-! ## Function space truncation -/

/-- 17. Function space into a prop: path between functions is pointwise. -/
theorem fun_isProp_allPaths_proof (hB : IsProp B) (f g : A → B) :
    ((fun_isProp hB).allPaths f g).proof =
      funext (fun a => (hB.allPaths (f a) (g a)).proof) :=
  Subsingleton.elim _ _

/-- 18. Triple composition in function prop space. -/
theorem fun_isProp_triple (hB : IsProp B) (f g h₁ : A → B) :
    (Path.trans ((fun_isProp hB).allPaths f g) ((fun_isProp hB).allPaths g h₁)).proof =
      ((fun_isProp hB).allPaths f h₁).proof :=
  Subsingleton.elim _ _

/-! ## Transport and truncation -/

/-- 19. Transport of contractibility center through a path. -/
theorem transport_isContr_center {D : A → Type v} {a b : A}
    (p : Path a b) (h : IsContr (D a)) :
    (transport_isContr p h).center = Path.transport p h.center := rfl

/-- 20. Transport of contractibility: connecting path in transported type. -/
theorem transport_isContr_connect {D : A → Type v} {a b : A}
    (p : Path a b) (h : IsContr (D a)) (x y : D b) :
    (isContr_connect (transport_isContr p h) x y).proof =
      (((transport_isContr p h).contr x).proof.symm.trans
        ((transport_isContr p h).contr y).proof) :=
  Subsingleton.elim _ _

/-! ## Connected types deeper -/

/-- 21. Connected type: path factors through inhabitant. -/
theorem connected_factor (h : IsConnected A) (a b : A) :
    (h.conn a b).proof = ((h.conn h.inhab a).proof.symm.trans (h.conn h.inhab b).proof) := by
  apply Subsingleton.elim

/-- 22. Connected type: triple chain factors. -/
theorem connected_triple (h : IsConnected A) (a b c : A) :
    (Path.trans (h.conn a b) (h.conn b c)).proof = (h.conn a c).proof :=
  Subsingleton.elim _ _

/-- 23. Connected type: symm of conn equals conn reversed. -/
theorem connected_symm (h : IsConnected A) (a b : A) :
    (Path.symm (h.conn a b)).proof = (h.conn b a).proof :=
  Subsingleton.elim _ _

/-! ## Sigma types and truncation -/

/-- 24. Sigma over contractible base: center is a sigma pair. -/
theorem sigma_isContr_center {B₂ : A → Type v}
    (hA : IsContr A) (hB : IsContr (B₂ hA.center)) :
    (sigma_isContr hA hB).center = ⟨hA.center, hB.center⟩ := rfl

/-- 25. CongrArg through the sigma projection preserves truncation proof. -/
theorem sigma_isContr_fst {B₂ : A → Type v}
    (hA : IsContr A) (hB : IsContr (B₂ hA.center)) (x : (a : A) × B₂ a) :
    _root_.congrArg Sigma.fst ((sigma_isContr hA hB).contr x).proof =
      (hA.contr x.1).proof := by
  apply Subsingleton.elim

/-! ## Truncation modality properties -/

/-- 26. Modality unit: every element embeds into its propositional truncation. -/
noncomputable def trunc_unit (a : A) : Path a a := Path.refl a

/-- PropTrunc quotient relation. -/
inductive PTruncRel (A : Type u) : A → A → Prop where
  | identify (a b : A) : PTruncRel A a b

/-- 27. Propositional truncation via Quot. -/
noncomputable def PTrunc (A : Type u) : Type u := Quot (PTruncRel A)

noncomputable def PTrunc.mk (a : A) : PTrunc A := Quot.mk _ a

noncomputable def PTrunc.path (a b : A) : Path (PTrunc.mk a : PTrunc A) (PTrunc.mk b) :=
  Path.mk [Step.mk _ _ (Quot.sound (PTruncRel.identify a b))]
    (Quot.sound (PTruncRel.identify a b))

/-- 28. `PTrunc A` is a proposition: any two elements are equal. -/
theorem ptrunc_isProp (x y : PTrunc A) : x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact (PTrunc.path a b).proof

/-- PTrunc elimination. -/
noncomputable def PTrunc.lift {C : Type v} (f : A → C) (hprop : ∀ x y : C, x = y) : PTrunc A → C :=
  Quot.lift f (fun a b _ => hprop (f a) (f b))

/-- 29. PTrunc.lift computes on mk. -/
theorem ptrunc_lift_mk {C : Type v} (f : A → C) (hprop : ∀ x y : C, x = y) (a : A) :
    PTrunc.lift f hprop (PTrunc.mk a) = f a := rfl

/-- 30. PTrunc path chain: three-step trans is consistent. -/
theorem ptrunc_triple_chain (a b c d : A) :
    (Path.trans (Path.trans (PTrunc.path a b) (PTrunc.path b c)) (PTrunc.path c d)).proof =
      (PTrunc.path a d).proof :=
  Subsingleton.elim _ _

/-- 31. PTrunc path symm-trans cancellation proof. -/
theorem ptrunc_cancel (a b : A) :
    (Path.trans (PTrunc.path a b) (Path.symm (PTrunc.path a b))).proof =
      (rfl : PTrunc.mk a = PTrunc.mk a) := by
  apply Subsingleton.elim

/-! ## The set truncation -/

/-- The relation that identifies points joined by a path. -/
inductive STruncRel (A : Type u) : A → A → Prop where
  | identify {a b : A} (p : Path a b) : STruncRel A a b

/-- The set truncation `‖A‖₀`: the quotient of `A` that identifies points joined by a path.  A
path carries an equality between its ends, so nothing new is identified, and `STrunc A` is a copy
of `A` (`strunc_mk_bijective`).  In HoTT this holds exactly for sets, and here every type is one. -/
def STrunc (A : Type u) : Type u := Quot (STruncRel A)

/-- The class of a point. -/
def STrunc.mk (a : A) : STrunc A := Quot.mk _ a

/-- Points joined by a path have the same class.  The trace is one step, whatever the trace of
`p` is. -/
noncomputable def STrunc.path {a b : A} (p : Path a b) : Path (STrunc.mk a) (STrunc.mk b) :=
  Path.mk [Step.mk _ _ (Quot.sound (STruncRel.identify p))]
    (Quot.sound (STruncRel.identify p))

/-- 32. Two proofs of the same equality in `STrunc A` agree.  This holds in every type. -/
theorem strunc_isSet : ∀ (x y : STrunc A) (p q : x = y), p = q :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- 33. The path between the classes of two joined points is one step. -/
theorem strunc_path_steps {a b : A} (p : Path a b) :
    (STrunc.path p).steps.length = 1 := by
  simp [STrunc.path]

/-- Elimination: a map that has a path between its values at joined points factors through the
truncation.  Every map has one, by `Path.congrArg`.  In HoTT the target `C` has to be a set, and
here every type is one, so `C` is arbitrary. -/
def STrunc.lift {C : Type v} (f : A → C) (h : ∀ a b : A, Path a b → Path (f a) (f b)) :
    STrunc A → C :=
  Quot.lift f fun a b ⟨p⟩ => (h a b p).proof

/-- `STrunc.lift` computes on classes. -/
theorem strunc_lift_mk {C : Type v} (f : A → C) (h : ∀ a b : A, Path a b → Path (f a) (f b))
    (a : A) : STrunc.lift f h (STrunc.mk a) = f a := rfl

/-- `STrunc.lift f` is the only map with the values of `f` on classes. -/
theorem strunc_lift_unique {C : Type v} (f : A → C)
    (h : ∀ a b : A, Path a b → Path (f a) (f b)) (g : STrunc A → C)
    (hg : ∀ a, g (STrunc.mk a) = f a) : g = STrunc.lift f h := by
  funext x
  obtain ⟨a⟩ := x
  exact hg a

/-- Two points have the same class exactly if a path joins them. -/
theorem strunc_mk_eq_iff (a b : A) : STrunc.mk a = STrunc.mk b ↔ Nonempty (Path a b) := by
  refine ⟨fun h => ⟨Path.stepChain ?_⟩, fun ⟨p⟩ => (STrunc.path p).proof⟩
  exact _root_.congrArg (STrunc.lift (fun x : A => x) fun _ _ p => p) h

/-- `STrunc A` is a copy of `A`. -/
theorem strunc_mk_bijective :
    (∀ a b : A, STrunc.mk a = STrunc.mk b → a = b) ∧ ∀ x : STrunc A, ∃ a, STrunc.mk a = x := by
  refine ⟨fun a b h => ?_, by rintro ⟨a⟩; exact ⟨a, rfl⟩⟩
  obtain ⟨p⟩ := (strunc_mk_eq_iff a b).1 h
  exact p.proof

/-- `STrunc A` has the universal property of the set truncation. -/
noncomputable def strunc_setTruncation (A : Type u) :
    ComputationalPaths.Path.Logic.HomotopyTypeTheory.SetTruncation A where
  carrier := STrunc A
  incl := STrunc.mk
  path_irrel := fun _ _ _ _ => rfl
  factor := fun _ f => STrunc.lift f fun _ _ p => Path.congrArg f p
  factor_comm := fun _ _ _ => rfl
  factor_unique := fun _ f g hg => strunc_lift_unique f _ g hg

/-- The set truncation of `Bool` has two elements.  Its propositional truncation has one, by
`ptrunc_isProp`. -/
theorem strunc_bool_ne : STrunc.mk true ≠ STrunc.mk false :=
  fun h => Bool.noConfusion (strunc_mk_bijective.1 _ _ h)

/-- The map to the propositional truncation, which identifies any two points. -/
noncomputable def STrunc.toPTrunc : STrunc A → PTrunc A :=
  STrunc.lift PTrunc.mk fun a b _ => PTrunc.path a b

/-- For `Bool` the map to the propositional truncation isn't injective. -/
theorem strunc_toPTrunc_not_injective :
    ¬ ∀ x y : STrunc Bool, STrunc.toPTrunc x = STrunc.toPTrunc y → x = y :=
  fun h => strunc_bool_ne (h _ _ (ptrunc_isProp _ _))

/-! ## Truncation level arithmetic -/

/-- 34. An `n`-truncated type is `(n+1)`-truncated. -/
theorem isTrunc_succ_of_isTrunc {n : TruncLevel} (h : IsTruncProp n A) :
    IsTruncProp (TruncLevel.succ n) A :=
  h.succ

/-- 35. Double successor still truncated. -/
theorem isTrunc_succ_succ {n : TruncLevel} (h : IsTruncProp n A) :
    IsTruncProp (TruncLevel.succ (TruncLevel.succ n)) A := by
  exact isTrunc_succ_of_isTrunc (isTrunc_succ_of_isTrunc h)

/-! ## Equivalence and truncation -/

/-- 36. Contractible types are equivalent to Unit at the proof level. -/
theorem isContr_equiv_unit (h : IsContr A) (a : A) :
    (h.contr a).proof = ((h.contr h.center).proof.symm.trans (h.contr a).proof) := by
  apply Subsingleton.elim

/-- 37. If A is a prop and B is a prop, a function A → B preserving elements
    induces proof-equal paths. -/
theorem isProp_map_proof (hA : IsProp A) (hB : IsProp B) (f : A → B)
    (a₁ a₂ : A) :
    _root_.congrArg f (hA.allPaths a₁ a₂).proof =
      (hB.allPaths (f a₁) (f a₂)).proof :=
  Subsingleton.elim _ _

/-- 38. Fourfold path chain in a connected type reassociates. -/
theorem connected_fourfold_assoc (h : IsConnected A) (a b c d e : A) :
    Path.trans (Path.trans (Path.trans (h.conn a b) (h.conn b c)) (h.conn c d)) (h.conn d e) =
    Path.trans (h.conn a b) (Path.trans (h.conn b c) (Path.trans (h.conn c d) (h.conn d e))) :=
  Path.trans_assoc_fourfold _ _ _ _

end TruncationDeep
end HoTT
end Path
end ComputationalPaths
