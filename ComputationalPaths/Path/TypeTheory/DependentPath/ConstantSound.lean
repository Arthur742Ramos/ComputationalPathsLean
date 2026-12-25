/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.BasePathValue

/-!
# Vertices, edges and cells respect the values

The value of an edge is chosen such that its reading is the link of the edge (`edgeVals`).

* `Values.read_quote`: then the reading of every base path is its link.
* `Values.TmSound.rel`: the path of a cell respects the values.  Its value has to go from the
  value of one side to the value of the other side, and this holds because the cell is a derivation.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}
  {v w z : X.graph.Vertex}

/-- Some value of an edge has the link of the edge as its reading. -/
theorem exists_edge (S : Families.{u} X.graph) (p : X.graph.Edge v w) :
    ∃ z : Value (Stage.one S).sq,
    (Code.id .base (.vertex v) (.vertex w) (vertexNet (Stage.one S) v).value
      (vertexNet (Stage.one S) w).value).Rt (Stage.one S) (.id _) (.edge p) (.path z) ∧
    readVal (.vertex v) (.vertex w) (.edge p) (vertexNet (Stage.one S) v).value z =
      (baseLink (Stage.one S) (.edge p)).value :=
  exists_readVal_eq (q := (Stage.one S).world.reading.path (.edge p)) (baseLink _ (.edge p))

/-- A constant value of a path is right if the value of its start moves to the value of its end. -/
theorem Code.Good.const_path {T : Code c} (hT : T.Good) {a b q : Tm S} {x y : Value c}
    (hq : c.world.Has q (.id T.ty a b)) (hy : T.Rt c (.id c) b y) (m : T.Mv a b q x y) :
    (Code.id T a b x y).Rt c (.id c) q (.path (y.res c.pr)) :=
  Code.right_id.2 ⟨hq, _, rfl, hT.res_var hy (ρ := c.pr) rfl, Value.pr_side _ _,
    (Value.pr_side y _).symm ▸ m⟩

/-- The values of the edges. -/
noncomputable def edgeVals (S : Families.{u} X.graph) : EdgeVals S :=
  fun _ _ p => .path (exists_edge S p).choose

namespace Values

variable {Γ : Ctx S} {a b d p q t : Tm S} {e : Asg c}

theorem val_vertex (E : EdgeVals S) (e : Asg c) (v : X.graph.Vertex) :
    val E (.vertex v) e = (vertexNet c v).value :=
  (congrArg Prod.fst (sem_vertex E e v)).trans (vertexVal_res _)

theorem sem_edge (E : EdgeVals S) (e : Asg c) (p : X.graph.Edge v w) : sem E (.edge p) e =
    ((E v w p).res (c.toOne v), .id .base (.vertex v) (.vertex w)
      ((vertexVal S v).res (c.toOne v)) ((vertexVal S w).res (c.toOne w))) := by rw [sem]

theorem val_edge (E : EdgeVals S) (e : Asg c) (p : X.graph.Edge v w) :
    val E (.edge p) e = (E v w p).res (c.toOne v) := congrArg Prod.fst (sem_edge E e p)

theorem code_vertices (E : EdgeVals S) (e : Asg c) (v w : X.graph.Vertex) :
    code E (.id .base (.vertex v) (.vertex w)) e =
      .id .base (.vertex v) (.vertex w) (vertexNet c v).value (vertexNet c w).value := by
  rw [code, sem_id, val_vertex, val_vertex, code, sem_base]; rfl

namespace TmSound

theorem vertex (E : EdgeVals S) (hΓ : Derivable X.rel (.ctx Γ)) (v : X.graph.Vertex) :
    TmSound E Γ (.vertex v) .base := by
  refine ⟨.vertex v hΓ, .mk .base fun c e _ => ⟨?_, ?_, fun c' ρ => ?_⟩⟩
  · rw [val_vertex, show code E .base e = _ from congrArg Prod.snd (sem_base E e)]
    exact (vertexNet c v).right
  · rw [code, code, sem_vertex, sem_base]
  · rw [val_vertex, val_vertex]
    exact (congrArg Net.value (vertexNet_res (v := v) ρ)).symm

theorem edge (hΓ : Derivable X.rel (.ctx Γ)) (p : X.graph.Edge v w) :
    TmSound (edgeVals S) Γ (.edge p) (.id .base (.vertex v) (.vertex w)) := by
  refine ⟨.edge p hΓ, .mk (.id (vertex _ hΓ v).2 (vertex _ hΓ w).2) fun c e _ =>
    ⟨?_, ?_, fun c' ρ => ?_⟩⟩
  · rw [val_edge, code_vertices]
    have hT : (Code.id .base (.vertex v) (.vertex w) (vertexNet (Stage.one S) v).value
      (vertexNet (Stage.one S) w).value).Good := ⟨trivial, (vertexNet _ v).right,
        (vertexNet _ w).right⟩
    have := hT.res_right (exists_edge S p).choose_spec.1 (c.toOne v)
    simp only [Code.res, Net.value_res, vertexNet_res] at this
    exact this
  · rw [code_vertices, code, sem_edge, vertexVal_res, vertexVal_res]
  · rw [val_edge, val_edge, Value.res_res, Stage.toOne_comp]

theorem quoted (hΓ : Derivable X.rel (.ctx Γ)) (p : BasePath X.graph v w) :
    TmSound (edgeVals S) Γ (quote S p) (.id .base (.vertex v) (.vertex w)) := by
  have hv := fun v => vertex (edgeVals S) hΓ v
  induction p with
  | edge e => exact edge hΓ e
  | refl v => exact (hv v).refl
  | symm p ih => exact symm (hv _) (hv _) ih
  | trans p q ih ih' => exact trans (hv _) (hv _) (hv _) ih ih'

end TmSound

/-! ## The reading of a base path -/

variable {E : EdgeVals S}

theorem exists_read_quote (hΓ : Derivable X.rel (.ctx Γ)) (f : Fits (edgeVals S) Γ e)
    (p : BasePath X.graph v w) :
    ∃ r : Net.Link (vertexNet c v) ((vertexNet c w).pull (c.world.reading.path p)),
      read (edgeVals S) (.vertex v) (.vertex w) (quote S p) e = r.value := by
  have hp := (TmSound.quoted hΓ p).2
  have hv := fun v => (TmSound.vertex (edgeVals S) hΓ v).2
  have hP : (hv v).path (hv w) hp f = c.world.reading.path p :=
    Subtype.ext ((quote_subst p _).trans (c.world.graphReading_path p).symm)
  exact hP ▸ exists_read_link (hv v) (hv w) hp f (val_vertex _ e v) (val_vertex _ e w)

theorem transRead_quote {p : BasePath X.graph v w} {q : BasePath X.graph w z}
    {r : Net.Link (vertexNet c v) ((vertexNet c w).pull (c.world.reading.path p))}
    {s : Net.Link (vertexNet c w) ((vertexNet c z).pull (c.world.reading.path q))}
    (hr : read E (.vertex v) (.vertex w) (quote S p) e = r.value)
    (hs : read E (.vertex w) (.vertex z) (quote S q) e = s.value) :
    transRead E (.vertex v) (.vertex w) (.vertex z) (quote S p) (quote S q) e =
      (r.comp ((s.pull (c.world.reading.path p)).comp
        ((vertexNet c z).assocLink (c.world.reading.path p) (c.world.reading.path q)))).value := by
  rw [transRead, hr, hs, val_vertex, quote_subst, quote_subst, ← Net.Link.value_comp,
    ← Net.Link.value_comp, ← c.world.graphReading_path p, ← c.world.graphReading_path q]
  exact congrArg (r.value.compAt _) (congrArg₂ (Value.compAt · _)
    (Net.Link.pull_value (c.world.reading.path p) s)
    (Net.assoc_value (c.world.reading.path p) (c.world.reading.path q) (vertexNet c z)))

/-- The link of a path between two base paths. -/
theorem recell_quote {p q : BasePath X.graph v w} (h : c.world.Has t
    (.id (Coef.pathTy S v w) (quote S p) (quote S q))) :
    (vertexNet c w).value.recell (.vertex v) (quote S p) (quote S q) t =
      ((vertexNet c w).cellLink (quotedCell t h)).value := by
  refine Eq.trans ?_ (Net.recell_value (q := c.world.reading.path p) (q' := c.world.reading.path q)
    (t := t) ?_ (vertexNet c w))
  · exact congrArg₂ (fun p q => (vertexNet c w).value.recell (.vertex v) p q t)
      (c.world.graphReading_path p).symm (c.world.graphReading_path q).symm
  · have : c.world.Has t (.id (.id .base (.vertex v) (.vertex w)) (c.world.graphReading.path p).1
        (c.world.graphReading.path q).1) := by
      rw [c.world.graphReading_path, c.world.graphReading_path]; exact h
    exact this

theorem cellRead_quote {p q : BasePath X.graph v w} (h : c.world.Has (t.subst e.tm)
    (.id (Coef.pathTy S v w) (quote S p) (quote S q))) :
    cellRead E (.vertex v) (.vertex w) (quote S p) (quote S q) t e =
      ((vertexNet c w).cellLink (quotedCell (t.subst e.tm) h)).value := by
  refine Eq.trans ?_ (recell_quote h)
  rw [cellRead, val_vertex, quote_subst, quote_subst]; rfl

/-- **The reading of the value of a base path is its link.** -/
theorem read_quote (hΓ : Derivable X.rel (.ctx Γ)) (f : Fits (edgeVals S) Γ e)
    (p : BasePath X.graph v w) :
    read (edgeVals S) (.vertex v) (.vertex w) (quote S p) e = (baseLink c p).value := by
  have hv := fun v => TmSound.vertex (edgeVals S) hΓ v
  have hq := fun {v w} (p : BasePath X.graph v w) => TmSound.quoted hΓ p
  induction p with
  | @edge v w p =>
      have h := (exists_edge S p).choose_spec
      have := readVal_res (vertexNet (Stage.one S) v)
        (q := (Stage.one S).world.reading.path (.edge p)) h.1 (c.toOne v)
      refine Eq.trans ?_ (this.trans ((congrArg (Value.res · _) h.2).trans (baseLink_res _ _)))
      have e₁ : (val (edgeVals S) (.edge p) e).link =
          (exists_edge S p).choose.res (c.toOne v).sq := by
        rw [val_edge, Value.link_res]; rfl
      exact congrArg₂ (readVal (.vertex v) (.vertex w) (.edge p)) ((val_vertex _ e v).trans
        (congrArg Net.value (vertexNet_res (v := v) (c.toOne v))).symm) e₁
  | refl v =>
      rw [baseLink_refl]
      exact (read_refl (hv v).2 f).trans (congrArg Value.unit (val_vertex _ e v))
  | trans p q ih ih' =>
      exact (read_trans (hv _) (hv _) (hv _) (hq p) (hq q) f).trans ((transRead_quote ih ih').trans
        (congrArg Net.Link.value (baseLink_trans p q)).symm)
  | @symm v w p ih =>
      obtain ⟨r, hr⟩ := exists_read_quote hΓ f p.symm
      have hc := read_cell (hv v) (hv v) (hq (p.trans p.symm)) (hq (.refl v))
        ((hv v).rinv (hv w) (hq p)) f
      let t : c.world.reading.path (p.trans p.symm) ⟶ c.world.reading.path (.refl v) :=
        c.world.reading.der (.law (Law.trans_symm p).baseEq)
      have ht : cellRead (edgeVals S) (.vertex v) (.vertex v) (quote S (p.trans p.symm))
          (quote S (.refl v)) (Tm.rinv .base (.vertex v) (.vertex w) (quote S p)) e =
            ((vertexNet c v).cellLink t).value := by
        have et : (Tm.rinv .base (.vertex v) (.vertex w) (quote S p)).subst e.tm =
            Tm.rinv .base (.vertex v) (.vertex w) (quote S p) := by
          rw [Tm.rinv_subst, quote_subst]; rfl
        have h : c.world.Has ((Tm.rinv .base (.vertex v) (.vertex w) (quote S p)).subst e.tm)
            (.id (Coef.pathTy S v v) (quote S (p.trans p.symm)) (quote S (.refl v))) := by
          rw [et]; exact World.Has.rinv (.quote c.world.ok p)
        refine (cellRead_quote h).trans (congrArg (fun η => ((vertexNet c v).cellLink η).value) ?_)
        refine Eq.symm ((Reading₂.der_law c.world.reading (.trans_symm p)).trans
          (Cell.mk_congr (Eq.trans ?_ et.symm)))
        exact congrArg (Tm.rinv .base (.vertex v) (.vertex w)) (c.world.graphReading_path p)
      have h₁ := (read_trans (hv _) (hv _) (hv _) (hq p) (hq p.symm) f).trans
        (transRead_quote ih hr)
      have h₂ : read (edgeVals S) (.vertex v) (.vertex v) (quote S (.refl v)) e =
          (baseLink c (.refl v)).value := by
        rw [baseLink_refl]
        exact (read_refl (hv v).2 f).trans (congrArg Value.unit (val_vertex _ e v))
      have h₃ := (baseLink_eq_iff (c := c) t).2 ⟨_, rfl⟩
      rw [hr]
      refine congrArg Net.Link.value (Net.pull_injective (c.world.reading.path p)
        (Net.Link.comp_right_cancel (m := (vertexNet c v).assocLink (c.world.reading.path p)
          (c.world.reading.path p.symm)) (Net.Link.comp_left_cancel (l := baseLink c p)
            (Net.Link.comp_right_cancel (m := (vertexNet c v).cellLink t)
              (Net.Link.value_injective ?_)))))
      refine Eq.trans ?_ ((hc.symm.trans h₂).trans (congrArg Net.Link.value ?_))
      · exact (Net.Link.value_comp _ _).symm.trans (congrArg₂ (Value.compAt · _) h₁.symm ht.symm)
      · exact h₃.symm.trans (congrArg (Net.Link.comp · _) (baseLink_trans p p.symm))

namespace TmSound

/-- **The path of a cell respects the values.** -/
theorem rel (hΓ : Derivable X.rel (.ctx Γ)) {p q : BasePath X.graph v w} (hr : X.rel v w p q) :
    TmSound (edgeVals S) Γ (.rel p q)
      (.id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q)) := by
  have hv := vertex (edgeVals S) hΓ v
  have hw := vertex (edgeVals S) hΓ w
  have hp := quoted (S := S) hΓ p
  have hq := quoted (S := S) hΓ q
  have hd : Derivable X.rel (.tm Γ (.rel p q)
    (.id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q))) := .rel hΓ hr
  refine ⟨hd, .mk (.id hp.2 hq.2) fun c e f => ?_⟩
  have hP := hp.2 f
  have hQ := hq.2 f
  have rP := hP.right
  have rQ := hQ.right
  have hT := hP.ty.good
  have hr' : c.world.Has (.rel p q)
      (.id (code (edgeVals S) (.id .base (.vertex v) (.vertex w)) e).ty (quote S p)
        (quote S q)) := by rw [code_vertices]; exact .rel c.world.ok hr
  rw [quote_subst] at rP rQ
  obtain ⟨y, m, ry⟩ := hT.mv_exists hr' rP
  have hy : y = val (edgeVals S) (quote S q) e := by
    have k := hT.const_path hr' ry m
    let e' := e.path (code (edgeVals S) (quote S p) e) ((quote S p).subst e.tm)
      (val (edgeVals S) (quote S p) e) (.id c) (quote S q) (.rel p q) y (.path (y.res c.pr))
    have g : Fits (edgeVals S) (pathCtx Γ (.id .base (.vertex v) (.vertex w)) (quote S p)) e' := by
      refine Fits.path (C := .base) hp.2 f ⟨?_, ?_⟩
      · change ((code _ (quote S p) e).res (.id c)).Rt _ _ _ _
        rw [Code.res_id, hP.code_eq]; exact ry
      · change (Code.id ((code _ (quote S p) e).res (.id c)) (((quote S p).subst e.tm).subst _) _
          ((val _ (quote S p) e).res (.id c)) y).Rt _ _ _ _
        rw [Code.res_id, hP.code_eq, Value.res_id, Stage.sub_id, Exp.subst_var, quote_subst]
        exact k
    have hv' := hv.wk₂ hp
    have hw' := hw.wk₂ hp
    have ew : (quote S p).wk.wk = quote S p := by rw [Exp.wk, Exp.wk, quote_ren, quote_ren]
    have hc := read_cell hv' hw' (hp.wk₂ hp) hp.endVar hp.pathVar g
    rw [ew] at hc
    have hΓ' := hp.endVar.ctx
    have h₀ : c.world.Has (.rel p q) (.id (Coef.pathTy S v w) (quote S p) (quote S q)) :=
      .rel c.world.ok hr
    have h₁ : cellRead (edgeVals S) (.vertex v) (.vertex w) (quote S p) (.var 1) (.var 0) e' =
        ((vertexNet c w).cellLink (quotedCell _ h₀)).value := by
      refine Eq.trans ?_ (recell_quote h₀)
      rw [cellRead, val_vertex, quote_subst]; rfl
    obtain ⟨cl, rfl, rfl⟩ := hr
    have h₂ := (baseLink_eq_iff (c := c) (quotedCell _ h₀)).2 ⟨.cell cl, c.world.reading_der _⟩
    have h₃ : read (edgeVals S) (.vertex v) (.vertex w) (.var 1) e' =
        read (edgeVals S) (.vertex v) (.vertex w) (quote S (X.right cl)) e := by
      refine hc.trans (Eq.trans ?_ ((congrArg Net.Link.value h₂).trans (read_quote hΓ f _).symm))
      exact (congrArg₂ (Value.compAt · _) (read_quote hΓ' g _) h₁).trans (Net.Link.value_comp _ _)
    rw [read, read, val_vertex, val_vertex, quote_subst,
      show val (edgeVals S) (.var 1) e' = y from congrArg Prod.fst (sem_var _ _ _)] at h₃
    rw [code_vertices] at ry rQ
    have e₁ := ry.path_link
    have e₂ := rQ.path_link
    refine e₁.trans (Eq.trans (congrArg Value.path ?_) e₂.symm)
    refine readVal_injective (N := vertexNet c v) (M := vertexNet c w)
      (q := c.world.reading.path (X.right cl)) ?_ ?_ ?_ <;>
        rw [show (c.world.reading.path (X.right cl)).1 = _ from c.world.graphReading_path _]
    · rw [e₁] at ry; exact ry
    · rw [e₂] at rQ; exact rQ
    · exact h₃
  rw [hy] at m
  have ev : sem (edgeVals S) (.rel p q) e = _ := sem_rel _ e p q
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [val, ev, code, sem_id, quote_subst, quote_subst]
    exact hT.const_path hr' rQ m
  · rw [code, code, ev, sem_id, quote_subst, quote_subst]
    exact Code.id_congr hQ.code_eq rfl rfl rfl rfl
  · rw [val, val, ev, sem_rel, hQ.val_res ρ]
    refine Eq.trans (congrArg Value.path ?_) (Value.res_path _ ρ).symm
    rw [Value.res_res, Value.res_res, Stage.pr_comp]

theorem point (hΓ : Derivable X.rel (.ctx Γ)) {F : S.Sym} (x : S.Pt F v) :
    TmSound (edgeVals S) Γ (.point x) (.fam F (.vertex v)) := by
  refine ⟨.point x hΓ, .mk .fam fun c e _ => ?_⟩
  have h : ∀ {c} (e : Asg c), sem (edgeVals S) (.point x) e = (.star, .fam F (.vertex v)) :=
    fun e => by rw [sem]
  have hF : code (edgeVals S) (.fam F (.vertex v)) e = .fam F (.vertex v) :=
    congrArg Prod.snd (sem_fam _ e _ _)
  rw [hF, val, code, h]
  refine ⟨⟨.point x c.world.ok, rfl⟩, rfl, fun c' ρ => ?_⟩
  rw [val, h]; rfl

theorem over (hΓ : Derivable X.rel (.ctx Γ)) {F : S.Sym} {p : X.graph.Edge v w} {x : S.Pt F v}
    {y : S.Pt F w} (h : S.Over p x y) : TmSound (edgeVals S) Γ (.over p x y)
      (.id (.fam F (.vertex w)) (Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex w) (.edge p)
        (.point x)) (.point y)) := by
  have hB : TySound (edgeVals S) (.base :: Γ) (.fam F (.var 0)) :=
    ⟨.fam F (.var (hΓ.cons (.base hΓ)) .zero), .fam⟩
  have ht := transport hB (vertex _ hΓ v) (vertex _ hΓ w) (edge hΓ p) (point hΓ x)
  have hd := Derivable.over (R := X.rel) (S := S) hΓ h
  have hy := point hΓ y
  refine ⟨hd, .mk (.id ht.2 hy.2) fun c e f => ?_⟩
  let T : Tm S := Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex w) (.edge p) (.point x)
  have eT : T.subst e.tm = T := Tm.transport_subst ..
  have hF : code (edgeVals S) (.fam F (.vertex w)) e = .fam F (.vertex w) :=
    congrArg Prod.snd (sem_fam _ e _ _)
  have ev : ∀ {c} (e : Asg c), sem (edgeVals S) (.over p x y) e =
      (.path .star, .id (.fam F (.vertex w)) T (.point y) .star .star) := fun e => by rw [sem]
  have rt := (ht.2 f).right
  have ry := (hy.2 f).right
  rw [show (Exp.fam F (.var 0)).subst (inst (.vertex w)) = .fam F (.vertex w) from rfl, hF] at rt
  rw [hF] at ry
  have ec : code (edgeVals S) (.id (.fam F (.vertex w)) T (.point y)) e =
      .id (.fam F (.vertex w)) T (.point y) .star .star := by
    refine (congrArg Prod.snd (sem_id _ e _ _ _)).trans (Code.id_congr hF eT rfl ?_ ?_)
    · exact rt.2
    · exact ry.2
  rw [ec, val, code, ev]
  refine ⟨?_, rfl, fun c' ρ => by rw [val, ev]; rfl⟩
  have hT : (Code.fam F (.vertex w) : Code c).Good := trivial
  have ho : c.world.Has (.over p x y) (.id (.fam F (.vertex w)) T (.point y)) :=
    .over c.world.ok h
  rw [rt.2, eT] at rt
  obtain ⟨z, m, rz⟩ := hT.mv_exists ho rt
  rw [rz.2] at m
  exact hT.const_path ho (ry.2 ▸ ry) m

end TmSound

end Values

end ComputationalPaths.DependentPath
