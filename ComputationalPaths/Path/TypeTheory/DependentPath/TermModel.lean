/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Model

/-!
# The groupoid model: terms

The term formers for the base type, families, dependent pairs and identity types,
each with the proof that it gives a section.

* `SemTm.step t`: a computation step to `t`, which denotes the identity path.
* `SemTm.eta s`: the eta step for pairs, which may turn pairs of base points.
* `SemTm.J`: path induction.

Path induction `J` denotes transport in the motive, along the arrow from
`(a, refl a)` to `(b, p)` whose first component is `p` itself.  This is why it
exists for every motive with transport, and why it says nothing about loops.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u w

variable {G : Graph.{u}} {S : Families.{u} G} {M : Model S} {C : SemCtx M}

/-! ## Constants and pairs -/

/-- A point that does not depend on the environment. -/
def SemTm.const (x : Pt M) : SemTm M := ⟨fun _ => x, fun _ => x.one⟩

/-- A pair. -/
def SemTm.pair (a b : SemTm M) : SemTm M :=
  ⟨fun γ => (a.obj γ).pair (b.obj γ), fun g => (a.arr g).pair (b.arr g)⟩

/-- The first projection. -/
def SemTm.fst (s : SemTm M) : SemTm M := ⟨fun γ => (s.obj γ).fst, fun g => (s.arr g).fst⟩

/-- The second projection. -/
def SemTm.snd (s : SemTm M) : SemTm M := ⟨fun γ => (s.obj γ).snd, fun g => (s.arr g).snd⟩

/-- A term of an identity type, from its points. -/
def SemTm.ofPath (p : Env M → Pt M) : SemTm M := ⟨p, fun g => (p g.tgt).one⟩

theorem GoodTm.vertex (v : G.Vertex) : GoodTm C (.base M) (.const (.ob (M.vertex v))) where
  ob _ := ⟨_, rfl⟩
  hom _ := ⟨M.B.one (M.vertex v), by rw [M.B.src_one, M.B.tgt_one]; rfl⟩
  one _ := rfl
  mul _ _ _ := ((Ar.mul_ar (by simp)).trans (by simp; rfl)).symm

theorem GoodTm.point (hC : GoodCtx C) {F : S.Sym} {v : G.Vertex} (x : S.Pt F v) :
    GoodTm C (.fam F (.const (.ob (M.vertex v)))) (.const (.el (M.pt x))) :=
  .discrete (t := fun _ => .el (M.pt x)) hC (fun _ => ⟨_, _, rfl, rfl, M.pt_fib x⟩)
    fun _ => congrArg Pt.el (M.act_one (M.pt_fib x))

theorem one_pair {k l : Skel} {x : Pt M} (h : x.sk = .pair k l) :
    x.one = x.fst.one.pair x.snd.one := by
  obtain ⟨_, x⟩ := x; cases h; rfl

theorem GoodTm.pair (hC : GoodCtx C) {A B : SemTy M} {a b : SemTm M} (hA : GoodTy C A)
    (hB : GoodTy (C.ext A) B) (ha : GoodTm C A a) (hb : GoodTm C (B.pull (cons a (.var M))) b) :
    GoodTm C (.sig A B) (.pair a b) where
  ob {γ} hγ := by
    have h := hb.ob hγ
    change B.Ob (SemSub.ob _ γ) _ at h
    rw [SemSub.cons_ob ha hγ] at h
    exact ⟨congr2 Skel.pair (hA.ob_sk hγ (ha.ob hγ)) (hB.ob_sk ⟨_, _, rfl, hγ, ha.ob hγ⟩ h),
      ha.ob hγ, h⟩
  hom {g} hg := by
    have h := hb.hom hg
    change B.Hom (SemSub.hom _ g) _ at h
    rw [SemSub.cons_hom hC ha hg] at h
    have h₁ := hA.of hC hg (ha.hom hg)
    have h₂ := hB.of (hC.ext hA) ⟨_, _, rfl, hg, ha.hom hg⟩ h
    exact ⟨⟨congr2 Skel.pair h₁.src h₂.src, congr2 Skel.pair h₁.tgt h₂.tgt,
      congr2 Skel.pair h₁.ar h₂.ar⟩, ha.hom hg, h⟩
  one hγ := congr2 Ar.pair (ha.one hγ) (hb.one hγ)
  mul {g h} hg hh e := by
    refine congr2 Ar.pair (ha.mul hg hh e) ((hb.mul hg hh e).trans ?_)
    change B.mulAr (SemSub.hom _ g) (SemSub.hom _ h) _ _ = _
    rw [SemSub.cons_hom hC ha hg, SemSub.cons_hom hC ha hh]; rfl

theorem GoodTm.fst {A B : SemTy M} {s : SemTm M} (hs : GoodTm C (.sig A B) s) :
    GoodTm C A (.fst s) where
  ob hγ := (hs.ob hγ).2.1
  hom hg := (hs.hom hg).2.1
  one hγ := (congrArg Ar.fst ((hs.one hγ).trans (one_pair (hs.ob hγ).1)) :)
  mul hg hh e := (congrArg Ar.fst (hs.mul hg hh e) :)

theorem GoodTm.snd (hC : GoodCtx C) {A B : SemTy M} {s : SemTm M}
    (hs : GoodTm C (.sig A B) s) : GoodTm C (B.pull (cons (.fst s) (.var M))) (.snd s) where
  ob {γ} hγ := by
    change B.Ob (SemSub.ob _ γ) _
    rw [SemSub.cons_ob hs.fst hγ]; exact (hs.ob hγ).2.2
  hom {g} hg := by
    change B.Hom (SemSub.hom _ g) _
    rw [SemSub.cons_hom hC hs.fst hg]; exact (hs.hom hg).2.2
  one hγ := (congrArg Ar.snd ((hs.one hγ).trans (one_pair (hs.ob hγ).1)) :)
  mul {g h} hg hh e := by
    refine (congrArg Ar.snd (hs.mul hg hh e)).trans ?_
    change _ = B.mulAr (SemSub.hom _ g) (SemSub.hom _ h) _ _
    rw [SemSub.cons_hom hC hs.fst hg, SemSub.cons_hom hC hs.fst hh]; rfl

/-- A term that agrees with a section is a section. -/
theorem GoodTm.congr {T : SemTy M} {t t' : SemTm M} (hC : GoodCtx C) (ht : GoodTm C T t)
    (h : ∀ {g}, C.Hom g → t'.hom g = t.hom g) : GoodTm C T t' := by
  have e : ∀ {γ}, C.Ob γ → t'.obj γ = t.obj γ := fun hγ => congrArg Arrow.src (h (hC.one hγ))
  refine ⟨fun hγ => e hγ ▸ ht.ob hγ, fun hg => h hg ▸ ht.hom hg, fun hγ => ?_, ?_⟩
  · exact (congrArg Arrow.ar (h (hC.one hγ))).trans ((ht.one hγ).trans (by rw [e hγ]))
  · intro g k hg hk f
    rw [h hg, h hk]
    exact (congrArg Arrow.ar (h (hC.mul hg hk f))).trans (ht.mul hg hk f)

/-! ## Computation steps -/

/-- The computation step to `t`: the identity path. -/
def SemTm.step (t : SemTm M) : SemTm M := .ofPath fun γ => (t.obj γ).one.toPt

/-- The eta step to `s`: the identity path, or a turn of the first component. -/
def SemTm.eta (s : SemTm M) : SemTm M := .ofPath fun γ => (s.obj γ).turn.toPt

/-- The triangle for `h` at the components of `s`: the identity path of an identity
path of the value of `h`. -/
def SemTm.triangle (h s : SemTm M) : SemTm M := .ofPath fun γ =>
  (h.obj (.cons (s.obj γ).snd (.cons (s.obj γ).fst γ))).one.toPt.one.toPt

section Terms

variable (hC : GoodCtx C)
include hC

/-- A term of an identity type, from arrows that commute with the actions of `a` and
`b`. -/
theorem GoodTm.ofPath {A : SemTy M} {a b : SemTm M} {p : Env M → Pt M} (hA : GoodTy C A)
    (sk : ∀ {γ}, C.Ob γ → (p γ).sk = .id (p γ).toAr.sk)
    (ob : ∀ {γ}, C.Ob γ → A.Hom γ.one (a.path b γ (p γ)))
    (sq : ∀ {g}, C.Hom g → A.mul g g.tgt.one (a.hom g) (a.path b g.tgt (p g.tgt)) =
      A.mul g.src.one g (a.path b g.src (p g.src)) (b.hom g)) :
    GoodTm C (.id A a b) (.ofPath p) :=
  .discrete hC (fun hγ => ⟨(sk hγ).trans (congrArg _ (hA.hom_sk (hC.one hγ) (ob hγ))), ob hγ⟩) sq

/-- Two terms that agree with `t` are connected by a computation step. -/
theorem GoodTm.step {T : SemTy M} {a b t : SemTm M} (hT : GoodTy C T) (ht : GoodTm C T t)
    (ha : ∀ {g}, C.Hom g → a.hom g = t.hom g) (hb : ∀ {g}, C.Hom g → b.hom g = t.hom g) :
    GoodTm C (.id T a b) (.step t) := by
  have e : ∀ {γ}, C.Ob γ → a.path b γ (t.obj γ).one.toPt = .one (t.obj γ) := fun {γ} hγ =>
    Arrow.ext (congrArg Arrow.src (ha (hC.one hγ)) : a.obj γ = t.obj γ)
      (congrArg Arrow.src (hb (hC.one hγ)) : b.obj γ = t.obj γ) rfl
  refine .ofPath hC hT (fun _ => rfl) (fun hγ => ?_) fun {g} hg => ?_
  · rw [e hγ]; exact hT.one hγ (ht.ob hγ)
  · rw [e (hC.src hg), e (hC.tgt hg), ha hg, hb hg]
    exact (hT.mul_one hg (ht.hom hg)).trans (hT.one_mul hg (ht.hom hg)).symm

omit hC in
/-- The action of a path on arrows is determined by its value. -/
theorem GoodTm.arr_id {A : SemTy M} {a b p : SemTm M} (hp : GoodTm C (.id A a b) p)
    {g : EHom M} (hg : C.Hom g) : p.arr g = (p.obj g.tgt).one := (hp.hom hg).2.2.2

omit hC in
/-- The square of a path and an arrow of environments. -/
theorem GoodTm.square {A : SemTy M} {a b p : SemTm M} (hp : GoodTm C (.id A a b) p)
    {g : EHom M} (hg : C.Hom g) :
    A.mul g g.tgt.one (a.hom g) (a.path b g.tgt (p.obj g.tgt)) =
      A.mul g.src.one g (a.path b g.src (p.obj g.src)) (b.hom g) := (hp.hom hg).2.2.1

/-! ### The eta step -/

omit hC in
private theorem eta_hom {A B : SemTy M} {s : SemTm M} (hs : GoodTm C (.sig A B) s) {g : EHom M}
    (hg : C.Hom g) : (SemTm.pair (.fst s) (.snd s)).hom g = s.hom g :=
  Arrow.pair_eta (hs.hom hg).1

/-- Away from pairs of base points the eta step is an identity path. -/
theorem GoodTm.eta_step {A B : SemTy M} {s : SemTm M} (hA : GoodTy C A)
    (hB : GoodTy (C.ext A) B) (hs : GoodTm C (.sig A B) s) :
    GoodTm C (.id (.sig A B) (.pair (.fst s) (.snd s)) s) (.step s) :=
  .step hC (.sig hC hA hB) hs (eta_hom hs) fun _ => rfl

/-- The eta step for pairs of points of a groupoid, if the first component turns by a natural
loop. -/
theorem GoodTm.eta_gpd {N : Gpd.{w}} {k : Skel} {pt : N.Ob → Pt M} {ar : N.Ar → Ar M}
    (c : IsCopy k pt ar) {l : N.Ob → N.Ar} (sl : ∀ v, N.src (l v) = v) (tl : ∀ v, N.tgt (l v) = v)
    (nat : ∀ p, N.mul (l (N.src p)) p (tl _) = N.mul p (l (N.tgt p)) (sl _).symm)
    (ht : ∀ v w, ((pt v).pair (pt w)).turn = (ar (l v)).pair (ar (N.one w))) {s : SemTm M}
    (hs : GoodTm C (.sig (.gpd k pt ar) (.gpd k pt ar)) s) :
    GoodTm C (.id (.sig (.gpd k pt ar) (.gpd k pt ar)) (.pair (.fst s) (.snd s)) s) (.eta s) := by
  have ob : ∀ {γ}, C.Ob γ → ∃ v w, s.obj γ = (pt v).pair (pt w) := by
    intro γ hγ
    obtain ⟨h, ⟨v, e⟩, ⟨w, e'⟩⟩ := hs.ob hγ
    exact ⟨v, w, by rw [← Pt.pair_eta h, e, e']⟩
  have pe : ∀ {γ v w}, s.obj γ = (pt v).pair (pt w) →
      (SemTm.pair (.fst s) (.snd s)).path s γ (s.obj γ).turn.toPt =
        Arrow.pair ⟨pt v, pt v, ar (l v)⟩ (.one (pt w)) := by
    intro γ v w e
    refine Arrow.ext ?_ e ?_
    · change (s.obj γ).fst.pair (s.obj γ).snd = _
      rw [e]; rfl
    · change (s.obj γ).turn = _
      rw [e, ht, ← c.one]; rfl
  refine .ofPath hC (.sig hC (.gpd c) (.gpd c)) (fun _ => rfl) (fun {γ} hγ => ?_) fun {g} hg => ?_
  · obtain ⟨v, w, e⟩ := ob hγ
    rw [pe e]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨l v, by rw [sl, tl]; rfl⟩,
      ⟨N.one w, by rw [N.src_one, N.tgt_one, ← c.one]; rfl⟩⟩
    · exact congr2 Skel.pair (c.pt_sk v) (c.pt_sk w)
    · exact congr2 Skel.pair (c.pt_sk v) (c.pt_sk w)
    · exact congr2 Skel.pair (c.ar_sk _) (c.pt_sk w)
  · rw [eta_hom hs hg]
    obtain ⟨h, ⟨p, hp⟩, ⟨q, hq⟩⟩ := hs.hom hg
    have es : s.hom g = Arrow.pair ⟨pt (N.src p), pt (N.tgt p), ar p⟩
        ⟨pt (N.src q), pt (N.tgt q), ar q⟩ := by
      rw [← Arrow.pair_eta h]; exact congr2 Arrow.pair hp hq
    rw [pe (congrArg Arrow.src es :), pe (congrArg Arrow.tgt es :), es]
    refine Arrow.ext rfl rfl ?_
    refine congr2 Ar.pair ?_ ?_
    · change Ar.mul (ar p) (ar _) = Ar.mul (ar _) (ar p)
      rw [c.mul (sl _).symm, c.mul (tl _), nat]
    · change Ar.mul (ar q) (pt _).one = Ar.mul (pt _).one (ar q)
      rw [c.one, c.one, c.mul (by simp), c.mul (by simp), N.mul_one, N.one_mul]

/-- At pairs of base points the eta step turns the first component. -/
theorem GoodTm.eta_base {s : SemTm M} (hs : GoodTm C (.sig (.base M) (.base M)) s) :
    GoodTm C (.id (.sig (.base M) (.base M)) (.pair (.fst s) (.snd s)) s) (.eta s) :=
  .eta_gpd hC .base M.src_turn M.tgt_turn M.turn_natural (fun _ _ => rfl) hs

end Terms

/-! ## Path induction -/

/-- The arrow from `(a, refl a)` to `(b, p)`.  Its first component is `p`. -/
def pathHom (a b p : SemTm M) (γ : Env M) : EHom M :=
  .cons ⟨(SemTm.step a).obj γ, p.obj γ, (p.obj γ).one⟩ (.cons (a.path b γ (p.obj γ)) γ.one)

/-- The action of `(b, p)` on an arrow. -/
def endHom (b p : SemTm M) (g : EHom M) : EHom M := .cons (p.hom g) (.cons (b.hom g) g)

/-- Path induction: transport in the motive along the arrow from `(a, refl a)` to
`(b, p)`. -/
noncomputable def SemTm.J (T : SemTy M) (a d b p : SemTm M) : SemTm M :=
  let L := fun γ => T.lift (pathHom a b p γ) (d.obj γ)
  { obj := fun γ => (L γ).tgt
    arr := fun g => Classical.epsilon fun x =>
      T.Hom (endHom b p g) ⟨(L g.src).tgt, (L g.tgt).tgt, x⟩ ∧
        T.mul (pathHom a b p g.src) (endHom b p g) (L g.src) ⟨(L g.src).tgt, (L g.tgt).tgt, x⟩ =
          T.mul (endHom a (.step a) g) (pathHom a b p g.tgt) (d.hom g) (L g.tgt) }

/-- The context of a motive. -/
abbrev motiveCtx (C : SemCtx M) (A : SemTy M) (a : SemTm M) : SemCtx M :=
  (C.ext A).ext (.id A.wk a.wk (.var M 0))

section J

variable {A T : SemTy M} {a b d p : SemTm M} (hC : GoodCtx C) (hA : GoodTy C A)
  (ha : GoodTm C A a)
include hC hA ha

theorem GoodTm.refl : GoodTm C (.id A a a) (.step a) :=
  .step hC hA ha (fun _ => rfl) fun _ => rfl

theorem GoodCtx.motive : GoodCtx (motiveCtx C A a) :=
  (hC.ext hA).ext (.id (hC.ext hA) hA.wk ha.wk .var_zero)

omit hA ha in
theorem GoodSub.motive (hb : GoodTm C A b) (hp : GoodTm C (.id A a b) p) :
    GoodSub C (motiveCtx C A a) (DependentPath.cons p (DependentPath.cons b (SemTm.var M))) :=
  .cons (T := .id A.wk a.wk (.var M 0)) hC (.inst hC hb) hp

omit hA ha in
theorem motive_hom (hb : GoodTm C A b) (hp : GoodTm C (.id A a b) p) {g : EHom M}
    (hg : C.Hom g) : SemSub.hom (cons p (cons b (SemTm.var M))) g = endHom b p g := by
  rw [SemSub.cons_hom hC hp hg, SemSub.cons_hom hC hb hg]; rfl

omit hA in
theorem hom_path (hA : GoodTy C A) (hp : GoodTm C (.id A a b) p) {γ : Env M} (hγ : C.Ob γ) :
    (motiveCtx C A a).Hom (pathHom a b p γ) := by
  have h := hp.ob hγ
  refine ⟨_, _, rfl, ⟨_, _, rfl, hC.one hγ, h.2⟩, ⟨((GoodTm.refl hC hA ha).ob hγ), h, ?_, rfl⟩⟩
  exact congrArg (fun r => A.mul γ.one γ.one r (a.path b γ (p.obj γ))) (ha.hom_one hγ)

omit hA ha in
/-- The two ways from `(a, refl a)` to `(b, p)` over an arrow agree. -/
theorem path_square (hp : GoodTm C (.id A a b) p) {g : EHom M} (hg : C.Hom g) :
    (motiveCtx C A a).mul (pathHom a b p g.src) (endHom b p g) =
      (motiveCtx C A a).mul (endHom a (.step a) g) (pathHom a b p g.tgt) :=
  let r : Arrow M := ⟨(SemTm.step a).obj g.src, p.obj g.tgt, (p.obj g.tgt).one⟩
  congr2 EHom.cons (rfl : r = r) (congr2 EHom.cons (hp.square hg).symm
    ((hC.one_mul hg).trans (hC.mul_one hg).symm))

variable (hb : GoodTm C A b) (hp : GoodTm C (.id A a b) p) (hT : GoodTy (motiveCtx C A a) T)
  (hd : GoodTm C (T.pull (cons (.step a) (cons a (.var M)))) d)
include hb hp hT hd

omit hb in
private theorem J_lift {γ : Env M} (hγ : C.Ob γ) :
    T.Hom (pathHom a b p γ) (T.lift (pathHom a b p γ) (d.obj γ)) ∧
      (T.lift (pathHom a b p γ) (d.obj γ)).src = d.obj γ := by
  refine hT.lift (hom_path hC ha hA hp hγ) ?_
  have := hd.ob hγ
  change T.Ob (SemSub.ob _ γ) _ at this
  rwa [SemSub.cons_ob (GoodTm.refl hC hA ha) hγ, SemSub.cons_ob ha hγ] at this

private theorem J_spec {g : EHom M} (hg : C.Hom g) :
    T.Hom (endHom b p g) ((SemTm.J T a d b p).hom g) ∧
      T.mul (pathHom a b p g.src) (endHom b p g) (T.lift (pathHom a b p g.src) (d.obj g.src))
          ((SemTm.J T a d b p).hom g) =
        T.mul (endHom a (.step a) g) (pathHom a b p g.tgt) (d.hom g)
          (T.lift (pathHom a b p g.tgt) (d.obj g.tgt)) := by
  have hr := GoodTm.refl hC hA ha
  have L := J_lift hC hA ha hp hT hd (hC.src hg)
  have L' := J_lift hC hA ha hp hT hd (hC.tgt hg)
  have hP := hom_path hC ha hA hp (hC.src hg)
  have hP' := hom_path hC ha hA hp (hC.tgt hg)
  have hB := (GoodSub.motive hC hb hp).hom hg
  have hR := (GoodSub.motive hC ha hr).hom hg
  have hd' := hd.hom hg
  change T.Hom (SemSub.hom _ g) _ at hd'
  rw [motive_hom hC hb hp hg] at hB
  rw [motive_hom hC ha hr hg] at hR hd'
  have hm := hT.mul hR hP' rfl hd' L'.1 L'.2.symm
  rw [← path_square hC hp hg] at hm
  obtain ⟨s, hs, e, k⟩ := hT.div hP hB rfl L.1 hm L.2
  have es : s = ⟨(T.lift (pathHom a b p g.src) (d.obj g.src)).tgt,
      (T.lift (pathHom a b p g.tgt) (d.obj g.tgt)).tgt, s.ar⟩ :=
    Arrow.ext e (congrArg Arrow.tgt k :) rfl
  rw [es] at hs k
  exact Classical.epsilon_spec (p := fun x => T.Hom (endHom b p g)
    ⟨(T.lift (pathHom a b p g.src) (d.obj g.src)).tgt,
      (T.lift (pathHom a b p g.tgt) (d.obj g.tgt)).tgt, x⟩ ∧
    T.mul (pathHom a b p g.src) (endHom b p g) (T.lift (pathHom a b p g.src) (d.obj g.src))
      ⟨(T.lift (pathHom a b p g.src) (d.obj g.src)).tgt,
        (T.lift (pathHom a b p g.tgt) (d.obj g.tgt)).tgt, x⟩ =
      T.mul (endHom a (.step a) g) (pathHom a b p g.tgt) (d.hom g)
        (T.lift (pathHom a b p g.tgt) (d.obj g.tgt))) ⟨s.ar, hs, k⟩

omit hT hd hb in
/-- The path that `u` gives along `p` is the action of `u` on the arrow of `p`. -/
theorem map_path {X : SemTy M} {v u : SemTm M} (hX : GoodTy C X) (hv : GoodTm C X v)
    (hu : GoodTm (motiveCtx C A a) X.wk.wk u) {γ : Env M} (hγ : C.Ob γ)
    (hs : u.obj (pathHom a b p γ).src = v.obj γ) :
    ((SemTm.J (.id X.wk.wk v.wk.wk u) a (.step v) b p).obj γ).toAr =
      u.arr (pathHom a b p γ) := by
  have hc := GoodCtx.motive hC hA ha
  have hP := hom_path hC ha hA hp hγ
  have o := hC.one hγ
  have L := (GoodTy.id hc hX.wk.wk hv.wk.wk hu).lift (x := (SemTm.step v).obj γ) hP (by
    refine ⟨congrArg Skel.id (hX.ob_sk hγ (hv.ob hγ)), ?_⟩
    have : SemTm.path v.wk.wk u (pathHom a b p γ).src ((SemTm.step v).obj γ) = .one (v.obj γ) :=
      Arrow.ext _root_.rfl hs _root_.rfl
    rw [this]; exact hX.one hγ (hv.ob hγ))
  have e₀ : SemTm.path v.wk.wk u (pathHom a b p γ).src
      ((SemTy.id X.wk.wk v.wk.wk u).lift (pathHom a b p γ) ((SemTm.step v).obj γ)).src =
        .one (v.obj γ) := by
    rw [L.2]; exact Arrow.ext _root_.rfl hs _root_.rfl
  have q := L.1.2.2.1
  dsimp only at q
  rw [e₀] at q
  have q : X.mul γ.one γ.one (v.hom γ.one) _ = X.mul γ.one γ.one (.one (v.obj γ))
    (u.hom (pathHom a b p γ)) := q
  rw [hv.hom_one hγ] at q
  have l := hX.one_mul o L.1.2.1.2
  have hu' : X.Hom γ.one (u.hom (pathHom a b p γ)) := hu.hom hP
  have r := hX.one_mul o hu'
  have r' : X.mul γ.one γ.one (.one (v.obj γ)) (u.hom (pathHom a b p γ)) =
      u.hom (pathHom a b p γ) := by rw [← hs]; exact r
  exact congrArg Arrow.ar (l.symm.trans (q.trans r'))

/-- **Path induction** in the model. -/
theorem GoodTm.J : GoodTm C (T.pull (cons p (cons b (.var M)))) (.J T a d b p) := by
  have hr := GoodTm.refl hC hA ha
  have L := fun {γ} (hγ : C.Ob γ) => J_lift hC hA ha hp hT hd hγ
  have Sp := fun {g} (hg : C.Hom g) => J_spec hC hA ha hb hp hT hd hg
  have hP := fun {γ} (hγ : C.Ob γ) => hom_path hC ha hA hp hγ
  have hB : ∀ {g}, C.Hom g → (motiveCtx C A a).Hom (endHom b p g) := fun hg =>
    motive_hom hC hb hp hg ▸ (GoodSub.motive hC hb hp).hom hg
  have hR : ∀ {g}, C.Hom g → (motiveCtx C A a).Hom (endHom a (.step a) g) := fun hg =>
    motive_hom hC ha hr hg ▸ (GoodSub.motive hC ha hr).hom hg
  have hD : ∀ {g}, C.Hom g → T.Hom (endHom a (.step a) g) (d.hom g) := fun hg => by
    have := hd.hom hg
    change T.Hom (SemSub.hom _ _) _ at this
    rwa [motive_hom hC ha hr hg] at this
  have hE := GoodCtx.motive hC hA ha
  have oB : ∀ {γ}, C.Ob γ → endHom b p γ.one = (Env.cons (p.obj γ) (.cons (b.obj γ) γ)).one :=
    fun hγ => congr2 EHom.cons (hp.hom_one hγ) (congr2 EHom.cons (hb.hom_one hγ) rfl)
  have oR : ∀ {γ}, C.Ob γ → endHom a (.step a) γ.one =
      (Env.cons ((SemTm.step a).obj γ) (.cons (a.obj γ) γ)).one :=
    fun hγ => congr2 EHom.cons (hr.hom_one hγ) (congr2 EHom.cons (ha.hom_one hγ) rfl)
  have mB : ∀ {g h}, C.Hom g → C.Hom h → g.tgt = h.src → endHom b p (C.mul g h) =
      (motiveCtx C A a).mul (endHom b p g) (endHom b p h) := fun hg hh e =>
    congr2 EHom.cons (hp.hom_mul hg hh e) (congr2 EHom.cons (hb.hom_mul hg hh e) rfl)
  have mR : ∀ {g h}, C.Hom g → C.Hom h → g.tgt = h.src → endHom a (.step a) (C.mul g h) =
      (motiveCtx C A a).mul (endHom a (.step a) g) (endHom a (.step a) h) := fun hg hh e =>
    congr2 EHom.cons (hr.hom_mul hg hh e) (congr2 EHom.cons (ha.hom_mul hg hh e) rfl)
  have dm : ∀ {g h}, C.Hom g → C.Hom h → g.tgt = h.src → d.hom (C.mul g h) =
      T.mul (endHom a (.step a) g) (endHom a (.step a) h) (d.hom g) (d.hom h) := by
    intro g h hg hh e
    rw [hd.hom_mul hg hh e, ← motive_hom hC ha hr hg, ← motive_hom hC ha hr hh]; rfl
  refine ⟨fun {γ} hγ => ?_, fun {g} hg => ?_, fun {γ} hγ => ?_, fun {g h} hg hh e => ?_⟩
  · change T.Ob (SemSub.ob _ γ) _
    rw [SemSub.cons_ob hp hγ, SemSub.cons_ob hb hγ]
    exact hT.tgt (hP hγ) (L hγ).1
  · change T.Hom (SemSub.hom _ g) _
    rw [motive_hom hC hb hp hg]; exact (Sp hg).1
  · obtain ⟨h₁, h₂⟩ := Sp (hC.one hγ)
    have o := hT.tgt (hP hγ) (L hγ).1
    have o' : (motiveCtx C A a).Ob (Env.cons (p.obj γ) (.cons (b.obj γ) γ)) := hE.tgt (hP hγ)
    rw [oB hγ] at h₁ h₂
    have k : (SemTm.J T a d b p).hom γ.one = .one ((SemTm.J T a d b p).obj γ) := by
      refine hT.cancel (hP hγ) (hE.one o') rfl (L hγ).1 h₁ (hT.one o' o) rfl rfl (h₂.trans ?_)
      rw [oR hγ, hd.hom_one hγ]
      have l := hT.one_mul (hP hγ) (L hγ).1
      have r := hT.mul_one (hP hγ) (L hγ).1
      rw [(L hγ).2] at l
      exact l.trans r.symm
    exact congrArg Arrow.ar k
  · obtain ⟨h₁, h₂⟩ := Sp hg
    obtain ⟨k₁, k₂⟩ := Sp hh
    obtain ⟨l₁, l₂⟩ := Sp (hC.mul hg hh e)
    have eJ : ((SemTm.J T a d b p).hom g).tgt = ((SemTm.J T a d b p).hom h).src :=
      congrArg (SemTm.J T a d b p).obj e
    have eB : (endHom b p g).tgt = (endHom b p h).src :=
      congrArg (fun γ => Env.cons (p.obj γ) (.cons (b.obj γ) γ)) e
    have eR : (endHom a (.step a) g).tgt = (endHom a (.step a) h).src :=
      congrArg (fun γ => Env.cons ((SemTm.step a).obj γ) (.cons (a.obj γ) γ)) e
    have hgt := hC.tgt hg
    have k : (SemTm.J T a d b p).hom (C.mul g h) = T.mul (endHom b p g) (endHom b p h)
        ((SemTm.J T a d b p).hom g) ((SemTm.J T a d b p).hom h) := by
      rw [mB hg hh e] at l₁ l₂
      refine hT.cancel (hP (hC.src hg)) (hE.mul (hB hg) (hB hh) eB) rfl (L (hC.src hg)).1 l₁
        (hT.mul (hB hg) (hB hh) eB h₁ k₁ eJ) rfl rfl (l₂.trans ?_)
      rw [← hT.assoc (hP (hC.src hg)) (hB hg) (hB hh) rfl eB (L (hC.src hg)).1 h₁ k₁ rfl eJ, h₂,
        path_square hC hp hg, mR hg hh e, dm hg hh e]
      have a₁ := hT.assoc (hR hg) (hR hh) (hP (hC.tgt hh)) eR rfl (hD hg) (hD hh)
        (L (hC.tgt hh)).1 (congrArg d.obj e) (L (hC.tgt hh)).2.symm
      refine a₁.trans ?_
      have eP : (pathHom a b p g.tgt).tgt = (endHom b p h).src := eB
      have a₂ := hT.assoc (hR hg) (hP hgt) (hB hh) rfl eP (hD hg) (L hgt).1 k₁ (L hgt).2.symm eJ
      refine Eq.trans ?_ a₂.symm
      rw [e, k₂, path_square hC hp hh]
    refine (congrArg Arrow.ar k).trans ?_
    change _ = T.mulAr (SemSub.hom _ g) (SemSub.hom _ h) _ _
    rw [motive_hom hC hb hp hg, motive_hom hC hb hp hh]; rfl

omit hb in
/-- Path induction at an identity path is the given term. -/
theorem J_refl (h : ∀ {g}, C.Hom g → b.hom g = a.hom g)
    (h' : ∀ {γ}, C.Ob γ → p.obj γ = (a.obj γ).one.toPt) {g : EHom M} (hg : C.Hom g) :
    (SemTm.J T a d b p).hom g = d.hom g := by
  have hr := GoodTm.refl hC hA ha
  have hb : GoodTm C A b := ha.congr hC h
  have eP : ∀ {γ}, C.Ob γ → pathHom a b p γ =
      (Env.cons ((SemTm.step a).obj γ) (.cons (a.obj γ) γ)).one := by
    intro γ hγ
    have e : b.obj γ = a.obj γ := congrArg Arrow.src (h (hC.one hγ))
    simp only [pathHom, SemTm.path, h' hγ, e]; rfl
  have hE := GoodCtx.motive hC hA ha
  have hR : (motiveCtx C A a).Hom (endHom a (.step a) g) :=
    motive_hom hC ha hr hg ▸ (GoodSub.motive hC ha hr).hom hg
  have hD : T.Hom (endHom a (.step a) g) (d.hom g) := by
    have := hd.hom hg
    change T.Hom (SemSub.hom _ _) _ at this
    rwa [motive_hom hC ha hr hg] at this
  have l : ∀ {γ}, C.Ob γ → T.lift (pathHom a b p γ) (d.obj γ) = .one (d.obj γ) := by
    intro γ hγ
    have := hE.src (hom_path hC ha hA hp hγ)
    rw [eP hγ]
    refine hT.lift_one this ?_
    have := hd.ob hγ
    change T.Ob (SemSub.ob _ γ) _ at this
    rwa [SemSub.cons_ob hr hγ, SemSub.cons_ob ha hγ] at this
  have eB : endHom b p g = endHom a (.step a) g := by
    refine congr2 EHom.cons ?_ (congr2 EHom.cons (h hg) rfl)
    refine Arrow.ext (h' (hC.src hg)) (h' (hC.tgt hg)) ?_
    rw [show (p.hom g).ar = p.arr g from rfl, hp.arr_id hg, h' (hC.tgt hg)]; rfl
  obtain ⟨h₁, h₂⟩ := J_spec hC hA ha hb hp hT hd hg
  rw [eB] at h₁ h₂
  rw [l (hC.src hg), l (hC.tgt hg), eP (hC.src hg), eP (hC.tgt hg)] at h₂
  have es : ((SemTm.J T a d b p).hom g).src = d.obj g.src :=
    congrArg Arrow.tgt (l (hC.src hg))
  have k₁ := hT.one_mul hR h₁
  rw [es] at k₁
  exact k₁.symm.trans (h₂.trans (hT.mul_one hR hD))

end J

end ComputationalPaths.DependentPath
