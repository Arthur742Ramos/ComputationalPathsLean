import ComputationalPaths.Path.TypeTheory.TypedPath.Full

/-!
# Two distinct rewrite reasons

The monograph (`paper/main.tex`, Example "Two distinct rewrite reasons") reduces
`(fun x => (fun y => y x) z) w` to `z w` in two ways, contracting the outer redex
first or the inner one first, and calls the two reasons different objects.

In the typed calculus they are different path terms (`outer_ne_inner`) and they
are equal up to `PathEq` (`outer_eq_inner`).  So the trace is kept by path terms,
and the loop that goes out by one reason and back by the other is trivial
(`reasons_loop`), as `embed_full` needs.

`outer_eq_inner` follows from the beta rule for paths alone: contracting the
outer redex commutes with a reduction inside its body.  The coherence rule is not
used for it.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}}

namespace TwoReasons

/-- The context `z : base → base, w : base`. -/
abbrev Γ₀ : Ctx := [.base, .arr .base .base]

/-- The variable `z`. -/
abbrev z : Tm G Γ₀ (.arr .base .base) := .var (.succ .zero)

/-- The variable `w`. -/
abbrev w : Tm G Γ₀ .base := .var .zero

/-- `y x`, in the context `z, w, x, y`. -/
abbrev inner : Tm G (.arr .base .base :: .base :: Γ₀) .base :=
  .app (.var .zero) (.var (.succ .zero))

/-- `(fun y => y x) z`, in the context `z, w, x`. -/
abbrev body : Tm G (.base :: Γ₀) .base := .app (.lam inner) (.var (.succ (.succ .zero)))

/-- `(fun x => (fun y => y x) z) w`. -/
abbrev start : Tm G Γ₀ .base := .app (.lam body) w

/-- Outer redex first, through `(fun y => y w) z`. -/
def outer : PathTm (G := G) start (.app z w) :=
  .trans (.beta body w rfl) (.beta (.app (.var .zero) (.var (.succ .zero))) z rfl)

/-- Inner redex first, through `(fun x => z x) w`. -/
def innerFirst : PathTm (G := G) start (.app z w) :=
  .trans (.app (.lam (.beta inner (.var (.succ (.succ .zero))) rfl)) (.refl w))
    (.beta (.app (.var (.succ (.succ .zero))) (.var .zero)) w rfl)

/-- Does the path begin by contracting the whole term? -/
def startsAtRoot : {Γ : Ctx} → {A : Ty} → {a b : Tm G Γ A} → PathTm a b → Bool
  | _, _, _, _, .beta _ _ _ => true
  | _, _, _, _, .trans p _ => startsAtRoot p
  | _, _, _, _, _ => false

/-- The two reasons are different path terms. -/
theorem outer_ne_inner : (outer : PathTm (G := G) _ _) ≠ innerFirst := fun h =>
  Bool.noConfusion (show true = false from congrArg startsAtRoot h)

/-- The two reasons are equal up to `PathEq`, by the beta rule for paths. -/
theorem outer_eq_inner : PathEq (outer (G := G)) innerFirst :=
  .sym <| (PathEq.trans_congr (.beta _ _) (.rfl _)).tr <|
    (PathEq.assoc _ _ _).tr <| .trans_congr (.rfl _) <|
      (PathEq.assoc _ _ _).tr <|
        (PathEq.trans_congr (.rfl _) (.symm_trans _)).tr (.trans_refl _)

/-- Out by one reason and back by the other is not a new loop. -/
theorem reasons_loop : PathEq ((outer (G := G)).trans innerFirst.symm) (.refl start) :=
  (PathEq.trans_congr outer_eq_inner (.rfl _)).tr (.trans_symm _)

/-- The first moves of the two reasons, computed from the terms: one contracts
the whole term and the other does not. -/
noncomputable def firstMoves :
    Path (startsAtRoot (outer (G := G)), startsAtRoot (innerFirst (G := G))) (true, false) :=
  Path.refl _

end TwoReasons

end ComputationalPaths.TypedPath
