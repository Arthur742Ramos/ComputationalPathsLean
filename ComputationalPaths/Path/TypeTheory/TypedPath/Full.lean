/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Coherence
import ComputationalPaths.Path.TypeTheory.TypedPath.Faithful

/-!
# No new loops

`embed_full`: every closed path term between two vertices, however it uses
products and functions, equals an embedded base path.  With faithfulness this
gives `baseEquivTyped`: base paths up to the groupoid laws are the same as
closed typed paths up to `PathEq`.

The proof is a logical relation.  A closed path at base type is *good* if it is
an embedded base path up to computation of its ends; at a product, if both
projections are good; at a function type, if it sends good paths to good paths.
Every term sends good arguments to good results (`act_good`, `subst_good`), so
every closed path term is good.

Two computations between the same points are identified by `PathEq.coherence`,
which is proved in `Coherence.lean`.

The statement is about closed terms.  `Open.lean` says what the path terms are in
a nonempty context and at every type.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}} {Γ Δ Θ : Ctx} {A B : Ty}

/-! ## Derived equations -/

namespace PathEq

theorem inv_unique {a b : Tm G Γ A} {p : PathTm a b} {q : PathTm b a}
    (h : PathEq (p.trans q) (.refl a)) : PathEq p q.symm :=
  (PathEq.trans_refl p).sym.tr <|
    (PathEq.trans_congr (.rfl p) (PathEq.trans_symm q).sym).tr <|
      (PathEq.assoc p q q.symm).sym.tr <|
        (PathEq.trans_congr h (.rfl _)).tr (.refl_trans _)

theorem conj_congr {a a' b b' : Tm G Γ A} {p q : PathTm a' b'} (h : PathTm a a')
    (h' : PathTm b' b) (e : PathEq p q) : PathEq (.conj h p h') (.conj h q h') :=
  .trans_congr (.rfl _) (.trans_congr e (.rfl _))

theorem conj_refl {a b : Tm G Γ A} (p : PathTm a b) : PathEq (.conj (.refl a) p (.refl b)) p :=
  (PathEq.refl_trans _).tr (.trans_refl _)

/-- Computations from a point to itself can be dropped, by the coherence theorem
`PathEq.coherence`. -/
theorem conj_comp {a b : Tm G Γ A} (p : PathTm a b) {h : PathTm a a} {h' : PathTm b b}
    (c : h.IsComp) (c' : h'.IsComp) : PathEq (.conj h p h') p :=
  (PathEq.trans_congr (.coherence ⟨h, c⟩ (.refl a))
    (.trans_congr (.rfl p) (.coherence ⟨h', c'⟩ (.refl b)))).tr (conj_refl p)

theorem conj_conj {a a' a'' b b' b'' : Tm G Γ A} (p : PathTm a'' b'') (h : PathTm a a')
    (k : PathTm a' a'') (k' : PathTm b'' b') (h' : PathTm b' b) :
    PathEq (.conj h (.conj k p k') h') (.conj (h.trans k) p (k'.trans h')) :=
  (PathEq.trans_congr (.rfl _) ((PathEq.assoc _ _ _).tr
    (.trans_congr (.rfl _) (.assoc _ _ _)))).tr (PathEq.assoc _ _ _).sym

theorem conj_trans {a a' b c c' m : Tm G Γ A} (p : PathTm a' m) (q : PathTm m c')
    (h : PathTm a a') {k : PathTm m b} {k' : PathTm b m} (h' : PathTm c' c)
    (e : PathEq (k.trans k') (.refl m)) :
    PathEq ((PathTm.conj h p k).trans (.conj k' q h')) (.conj h (p.trans q) h') :=
  have mid : PathEq (k.trans (.conj k' q h')) (q.trans h') :=
    (PathEq.assoc _ _ _).sym.tr <| (PathEq.trans_congr e (.rfl _)).tr (.refl_trans _)
  (PathEq.assoc _ _ _).tr <| .trans_congr (.rfl _) <|
    (PathEq.assoc _ _ _).tr <| (PathEq.trans_congr (.rfl _) mid).tr (PathEq.assoc _ _ _).sym

theorem conj_symm {a a' b b' : Tm G Γ A} (p : PathTm a' b') (h : PathTm a a')
    (h' : PathTm b' b) :
    PathEq (PathTm.conj h p h').symm (.conj h'.symm p.symm h.symm) :=
  .sym <| inv_unique <| (conj_trans _ _ _ _ (.symm_trans h)).tr <|
    (conj_congr _ _ (.symm_trans p)).tr <|
      (PathEq.trans_congr (.rfl _) (.refl_trans _)).tr (.symm_trans h')

theorem fst_conj {a a' b b' : Tm G Γ (.prod A B)} (p : PathTm a' b') (h : PathTm a a')
    (h' : PathTm b' b) : PathEq (PathTm.conj h p h').fst (.conj h.fst p.fst h'.fst) :=
  (PathEq.fst_trans _ _).tr <| .trans_congr (.rfl _) (.fst_trans _ _)

theorem snd_conj {a a' b b' : Tm G Γ (.prod A B)} (p : PathTm a' b') (h : PathTm a a')
    (h' : PathTm b' b) : PathEq (PathTm.conj h p h').snd (.conj h.snd p.snd h'.snd) :=
  (PathEq.snd_trans _ _).tr <| .trans_congr (.rfl _) (.snd_trans _ _)

theorem app_conj {f f' g g' : Tm G Γ (.arr A B)} {a b : Tm G Γ A} (p : PathTm f' g')
    (h : PathTm f f') (h' : PathTm g' g) (q : PathTm a b) :
    PathEq ((PathTm.conj h p h').app q)
      (.conj (h.app (.refl a)) (p.app q) (h'.app (.refl b))) :=
  (PathEq.app_congr (.rfl _) (conj_refl q).sym).tr <|
    (PathEq.app_trans _ _ _ _).tr <| .trans_congr (.rfl _) (.app_trans _ _ _ _)

theorem fst_symm {a b : Tm G Γ (.prod A B)} (p : PathTm a b) : PathEq p.symm.fst p.fst.symm :=
  inv_unique <| (PathEq.fst_trans _ _).sym.tr <|
    (PathEq.fst_congr (.symm_trans p)).tr (.fst_refl _)

theorem snd_symm {a b : Tm G Γ (.prod A B)} (p : PathTm a b) : PathEq p.symm.snd p.snd.symm :=
  inv_unique <| (PathEq.snd_trans _ _).sym.tr <|
    (PathEq.snd_congr (.symm_trans p)).tr (.snd_refl _)

theorem app_symm {f g : Tm G Γ (.arr A B)} {a b : Tm G Γ A} (p : PathTm f g) (q : PathTm a b) :
    PathEq (p.symm.app q) (p.app q.symm).symm :=
  inv_unique <| (PathEq.app_trans _ _ _ _).sym.tr <|
    (PathEq.app_congr (.symm_trans p) (.trans_symm q)).tr (.app_refl _ _)

/-- Apply a path of functions at the source, then move the argument. -/
theorem app_split {f g : Tm G Γ (.arr A B)} {a b : Tm G Γ A} (p : PathTm f g) (q : PathTm a b) :
    PathEq (p.app q) ((p.app (.refl a)).trans ((PathTm.refl g).app q)) :=
  (PathEq.app_congr (PathEq.trans_refl p).sym (PathEq.refl_trans q).sym).tr
    (.app_trans _ _ _ _)

end PathEq

/-! ## Good paths -/

/-- The logical relation on closed path terms. -/
def Good : (A : Ty) → {a b : Tm G [] A} → PathTm a b → Prop
  | .base, a, b, p => ∃ (v w : G.Vertex) (h : Comp a (.vertex v)) (h' : Comp (.vertex w) b)
      (e : BasePath G v w), PathEq p (.conj h.1 (embed e) h'.1)
  | .prod A B, _, _, p => Good A p.fst ∧ Good B p.snd
  | .arr A B, _, _, p => ∀ {u u' : Tm G [] A} (q : PathTm u u'), Good A q → Good B (p.app q)

namespace Good

theorem congr : ∀ {A : Ty} {a b : Tm G [] A} {p q : PathTm a b},
    PathEq p q → Good A p → Good A q
  | .base, _, _, _, _, e, ⟨v, w, h, h', x, hx⟩ => ⟨v, w, h, h', x, e.sym.tr hx⟩
  | .prod _ _, _, _, _, _, e, ⟨h, h'⟩ => ⟨h.congr (.fst_congr e), h'.congr (.snd_congr e)⟩
  | .arr _ _, _, _, _, _, e, h => fun r hr => (h r hr).congr (.app_congr e (.rfl r))

theorem of_heq {a a' b b' : Tm G [] A} (ha : a = a') (hb : b = b') {p : PathTm a b}
    {p' : PathTm a' b'} (e : HEq p p') (h : Good A p) : Good A p' := by
  subst ha hb; cases e; exact h

theorem conj : ∀ {A : Ty} {a a' b b' : Tm G [] A} {p : PathTm a' b'} (h : Comp a a')
    (h' : Comp b' b), Good A p → Good A (.conj h.1 p h'.1)
  | .base, _, _, _, _, _, k, k', ⟨v, w, h, h', x, hx⟩ =>
      ⟨v, w, k.trans h, h'.trans k', x, (PathEq.conj_congr _ _ hx).tr (.conj_conj _ _ _ _ _)⟩
  | .prod _ _, _, _, _, _, _, k, k', ⟨h, h'⟩ =>
      ⟨(h.conj k.fst k'.fst).congr (PathEq.fst_conj _ _ _).sym,
        (h'.conj k.snd k'.snd).congr (PathEq.snd_conj _ _ _).sym⟩
  | .arr _ _, _, _, _, _, _, k, k', h => fun r hr =>
      ((h r hr).conj (k.app (.refl _)) (k'.app (.refl _))).congr (PathEq.app_conj _ _ _ _).sym

theorem symm_trans (A : Ty) :
    (∀ {a b : Tm G [] A} {p : PathTm a b}, Good A p → Good A p.symm) ∧
    (∀ {a b c : Tm G [] A} {p : PathTm a b} {q : PathTm b c},
      Good A p → Good A q → Good A (p.trans q)) := by
  induction A with
  | base =>
      constructor
      · rintro a b p ⟨v, w, h, h', x, hx⟩
        exact ⟨w, v, h'.symm, h.symm, x.symm, (PathEq.symm_congr hx).tr (.conj_symm _ _ _)⟩
      · rintro a b c p q ⟨v, w, h, h', x, hx⟩ ⟨v', w', k, k', y, hy⟩
        obtain rfl : w = v' := vertex_injective ⟨h'.trans k⟩
        exact ⟨v, w', h, k', x.trans y, (PathEq.trans_congr hx hy).tr (.conj_trans _ _ _ _
          (.coherence (h'.trans k) (.refl _)))⟩
  | prod A B ihA ihB =>
      exact ⟨fun h => ⟨(ihA.1 h.1).congr (PathEq.fst_symm _).sym,
          (ihB.1 h.2).congr (PathEq.snd_symm _).sym⟩,
        fun h h' => ⟨(ihA.2 h.1 h'.1).congr (PathEq.fst_trans _ _).sym,
          (ihB.2 h.2 h'.2).congr (PathEq.snd_trans _ _).sym⟩⟩
  | arr A B ihA ihB =>
      constructor
      · intro a b p h u u' r hr
        exact (ihB.1 (h r.symm (ihA.1 hr))).congr (PathEq.app_symm _ _).sym
      · intro a b c p q h h' u u' r hr
        have hu : Good A (PathTm.refl u') := (ihA.2 (ihA.1 hr) hr).congr (.symm_trans r)
        exact (ihB.2 (h r hr) (h' _ hu)).congr
          ((PathEq.app_trans _ _ _ _).sym.tr (.app_congr (.rfl _) (.trans_refl r)))

theorem symm {a b : Tm G [] A} {p : PathTm a b} (h : Good A p) : Good A p.symm :=
  (symm_trans A).1 h

theorem trans {a b c : Tm G [] A} {p : PathTm a b} {q : PathTm b c} (h : Good A p)
    (h' : Good A q) : Good A (p.trans q) :=
  (symm_trans A).2 h h'

theorem src {a b : Tm G [] A} {p : PathTm a b} (h : Good A p) : Good A (.refl a) :=
  (h.trans h.symm).congr (.trans_symm p)

theorem tgt {a b : Tm G [] A} {p : PathTm a b} (h : Good A p) : Good A (.refl b) :=
  (h.symm.trans h).congr (.symm_trans p)

theorem refl_vertex (v : G.Vertex) : Good .base (PathTm.refl (.vertex v : Tm G [] .base)) :=
  ⟨v, v, .refl _, .refl _, .refl v, (PathEq.conj_refl _).sym⟩

theorem pair {a a' : Tm G [] A} {b b' : Tm G [] B} {p : PathTm a a'} {q : PathTm b b'}
    (h : Good A p) (h' : Good B q) : Good (.prod A B) (p.pair q) :=
  ⟨(h.conj (.fstBeta _ _) (Comp.fstBeta _ _).symm).congr (PathEq.fst_beta p q).sym,
    (h'.conj (.sndBeta _ _) (Comp.sndBeta _ _).symm).congr (PathEq.snd_beta p q).sym⟩

/-- Goodness of an abstraction, from its body at a point and the action of its
target on a path. -/
theorem lam {b b' : Tm G [A] B} {p : PathTm b b'}
    (h : ∀ u : Tm G [] A, Good A (.refl u) → Good B (p.subst (inst u)))
    (h' : ∀ {u u' : Tm G [] A} (r : PathTm u u'), Good A r → Good B (b'.act (instPath r))) :
    Good (.arr A B) p.lam := fun r hr =>
  (((h _ hr.src).conj (.beta _ _) (Comp.beta _ _).symm).congr (PathEq.beta p _).sym |>.trans <|
    ((h' r hr).conj (.beta _ _) (Comp.beta _ _).symm).congr (PathEq.beta_act b' r).sym).congr
      (PathEq.app_split _ r).sym

/-- A computation from a good point is good. -/
theorem comp {a b : Tm G [] A} (h : Comp a b) (ha : Good A (.refl a)) : Good A h.1 :=
  (ha.conj (.refl _) h).congr ((PathEq.refl_trans _).tr (.refl_trans _))

end Good

/-- Every point term sends good paths to good paths. -/
theorem act_good (t : Tm G Γ A) : ∀ {σ τ : Sub G Γ []} (q : SubPath σ τ),
    (∀ A x, Good A (q A x)) → Good A (t.act q) := by
  induction t with
  | var x => exact fun q h => h _ x
  | vertex v => exact fun _ _ => .refl_vertex v
  | pair a b ih ih' => exact fun q h => .pair (ih q h) (ih' q h)
  | fst a ih => exact fun q h => (ih q h).1
  | snd a ih => exact fun q h => (ih q h).2
  | app f a ih ih' => exact fun q h => ih q h _ (ih' q h)
  | lam b ih =>
      intro σ τ q h
      refine Good.lam (fun u hu => ?_) (fun {u u'} r hr => ?_)
      · refine Good.of_heq (Tm.subst_subst _ _ _).symm (Tm.subst_subst _ _ _).symm
          (b.act_subst q.lift (inst u)).symm (ih _ fun C x => ?_)
        cases x with
        | zero => exact hu
        | succ x =>
            exact Good.of_heq (Tm.subst_wk_inst _ _).symm (Tm.subst_wk_inst _ _).symm
              ((q _ x).subst_wk_inst u).symm (h _ x)
      · refine Good.of_heq (Tm.subst_subst _ _ _).symm (Tm.subst_subst _ _ _).symm
          (b.subst_act τ.lift (instPath r)).symm (ih _ fun C x => ?_)
        cases x with
        | zero => exact hr
        | succ x =>
            have e := (Tm.subst_var (τ _ x)).symm
            have h₁ : Good _ (PathTm.refl ((τ _ x).subst fun _ y => .var y)) :=
              Good.of_heq e e (heq_refl e) (h _ x).tgt
            exact Good.of_heq (Tm.subst_ren _ _ _).symm (Tm.subst_ren _ _ _).symm
              ((τ _ x).ren_act wk (instPath r)).symm (h₁.congr ((τ _ x).act_refl _).sym)

/-- Every point term, closed by good points, is good. -/
theorem point_good (t : Tm G Γ A) (σ : Sub G Γ []) (hσ : ∀ A x, Good A (.refl (σ A x))) :
    Good A (.refl (t.subst σ)) :=
  (act_good t _ hσ).congr (t.act_refl σ)

/-- Every path term, closed by good points, is good. -/
theorem subst_good {a b : Tm G Γ A} (p : PathTm a b) : ∀ (σ : Sub G Γ []),
    (∀ A x, Good A (.refl (σ A x))) → Good A (p.subst σ) := by
  induction p with
  | edge e => exact fun _ _ => ⟨_, _, .refl _, .refl _, .edge e, (PathEq.conj_refl _).sym⟩
  | refl a => exact point_good a
  | fstBeta a b => exact fun σ hσ => .comp (.fstBeta _ _) (point_good (Tm.pair a b).fst σ hσ)
  | sndBeta a b => exact fun σ hσ => .comp (.sndBeta _ _) (point_good (Tm.pair a b).snd σ hσ)
  | pairEta a => exact fun σ hσ => .comp (.pairEta _) (point_good a σ hσ)
  | beta b a h =>
      exact fun σ hσ => .comp ⟨(PathTm.beta b a h).subst σ, trivial⟩
        (point_good (.app (.lam b) a) σ hσ)
  | eta f h => exact fun σ hσ => .comp ⟨(PathTm.eta f h).subst σ, trivial⟩ (point_good f σ hσ)
  | symm p ih => exact fun σ hσ => (ih σ hσ).symm
  | trans p q ih ih' => exact fun σ hσ => (ih σ hσ).trans (ih' σ hσ)
  | pair p q ih ih' => exact fun σ hσ => .pair (ih σ hσ) (ih' σ hσ)
  | fst p ih => exact fun σ hσ => (ih σ hσ).1
  | snd p ih => exact fun σ hσ => (ih σ hσ).2
  | app p q ih ih' => exact fun σ hσ => ih σ hσ _ (ih' σ hσ)
  | @lam Γ A B b b' p ih =>
      intro σ hσ
      refine Good.lam (fun u hu => ?_) (fun {u u'} r hr => act_good _ _ fun C x => ?_)
      · refine Good.of_heq (Tm.subst_subst _ _ _).symm (Tm.subst_subst _ _ _).symm
          (p.subst_subst σ.lift (inst u)).symm (ih _ fun C x => ?_)
        cases x with
        | zero => exact hu
        | succ x =>
            have e := (Tm.subst_wk_inst (σ _ x) u).symm
            exact Good.of_heq e e (heq_refl e) (hσ _ x)
      · cases x with
        | zero => exact hr
        | succ x => cases x

/-- Every closed path term is good. -/
theorem closed_good {a b : Tm G [] A} (p : PathTm a b) : Good A p :=
  Good.of_heq (Tm.subst_var a) (Tm.subst_var b) p.subst_var
    (subst_good p _ fun _ x => by cases x)

/-! ## Fullness -/

/-- **No new loops.**  Every closed path term between two vertices equals an
embedded base path. -/
theorem embed_full {v w : G.Vertex}
    (p : PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)) :
    ∃ e : BasePath G v w, PathEq p (embed e) := by
  obtain ⟨v', w', h, h', e, he⟩ := closed_good p
  obtain rfl := vertex_injective ⟨h⟩
  obtain rfl := vertex_injective ⟨h'⟩
  exact ⟨e, he.tr (.conj_comp _ h.2 h'.2)⟩

/-- Every closed point of base type computes to exactly one vertex, so there
are no new base points either. -/
theorem closed_base_point (a : Tm G [] .base) :
    ∃ v : G.Vertex, Conv a (.vertex v) ∧ ∀ w, Conv a (.vertex w) → w = v := by
  obtain ⟨v, _, h, _⟩ := closed_good (PathTm.refl a)
  exact ⟨v, ⟨h⟩, fun w ⟨h'⟩ => vertex_injective ⟨h'.symm.trans h⟩⟩

/-! ## The two theorems together -/

/-- Closed typed paths between two vertices, up to `PathEq`. -/
def TypedClass (G : Graph.{u}) (v w : G.Vertex) : Type u :=
  Quotient (α := PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)) ⟨PathEq, .rfl, .sym, .tr⟩

/-- The class of a typed path. -/
def TypedClass.mk {v w : G.Vertex} (p : PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)) :
    TypedClass G v w :=
  Quotient.mk _ p

/-- Composition of typed classes. -/
def TypedClass.trans {v w x : G.Vertex} :
    TypedClass G v w → TypedClass G w x → TypedClass G v x :=
  Quotient.lift₂ (fun p q => .mk (p.trans q))
    fun _ _ _ _ h h' => Quotient.sound (.trans_congr h h')

/-- The embedding on classes. -/
def embedClass {v w : G.Vertex} : BaseClass G v w → TypedClass G v w :=
  Quotient.lift (fun p => .mk (embed p)) fun _ _ h => Quotient.sound (embed_congr h)

theorem embedClass_trans {v w x : G.Vertex} (p : BaseClass G v w) (q : BaseClass G w x) :
    embedClass (p.trans q) = (embedClass p).trans (embedClass q) := by
  induction p using Quotient.ind
  induction q using Quotient.ind
  rfl

theorem embedClass_injective {v w : G.Vertex} {p q : BaseClass G v w}
    (h : embedClass p = embedClass q) : p = q := by
  induction p using Quotient.ind
  induction q using Quotient.ind
  exact Quotient.sound (embed_faithful (Quotient.exact h))

theorem embedClass_surjective {v w : G.Vertex} (p : TypedClass G v w) :
    ∃ e, embedClass e = p := by
  induction p using Quotient.ind with | _ p =>
  obtain ⟨e, he⟩ := embed_full p
  exact ⟨e.cls, Quotient.sound he.sym⟩

/-- **Conservativity and fullness.**  Base paths up to the groupoid laws are the
closed typed paths up to `PathEq`.  At `v = w` this compares the loops at `v`,
and by `embedClass_trans` it respects composition. -/
noncomputable def baseEquivTyped (G : Graph.{u}) (v w : G.Vertex) :
    Path.SimpleEquiv (BaseClass G v w) (TypedClass G v w) where
  toFun := embedClass
  invFun p := (embedClass_surjective p).choose
  left_inv p := embedClass_injective (embedClass_surjective (embedClass p)).choose_spec
  right_inv p := (embedClass_surjective p).choose_spec

/-! ## A loop that goes through a function -/

/-- Send the circle's loop through `fun x => (x, x).2` applied to a vertex, and
move the ends back to the vertex. -/
def detour : PathTm (G := circle) (Γ := []) (.vertex ()) (.vertex ()) :=
  let f : Tm circle [] (.arr .base .base) := .lam (.snd (.pair (.var .zero) (.var .zero)))
  let h : Comp (.app f (.vertex ())) (.vertex ()) := (Comp.beta _ _).trans (.sndBeta _ _)
  .conj h.symm.1 ((PathTm.refl f).app (.edge ())) h.1

/-- The detour is the loop itself. -/
theorem detour_eq : PathEq detour (embed circleLoop) :=
  (PathEq.conj_congr _ _ (.beta_act _ _)).tr <| (PathEq.conj_conj _ _ _ _ _).tr <|
    (PathEq.conj_congr _ _ (.snd_beta _ _)).tr <| (PathEq.conj_conj _ _ _ _ _).tr <|
      .conj_comp _ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ ⟨trivial, trivial, trivial, trivial⟩

/-- Any base path that `embed_full` may return for the detour winds once. -/
noncomputable def detourWinding {e : BasePath circle () ()} (h : PathEq detour (embed e)) :
    Path (winding e) 1 :=
  Path.stepChain (winding_eq (embed_faithful (h.sym.tr detour_eq)))

end ComputationalPaths.TypedPath
