/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UnprojTyping

/-!
# The translation has no projections

The terms of `SplitProjections.lean` are built without the projections, so the translation
`Exp.unproj` gives expressions without them (`Exp.noProj_unproj`).  Together with `unprojs` and
`SplitOnly.Derivable.of_noProj` this turns each judgement of the calculus with projections into one
of the calculus without them.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {k : Kind} {R : Relations G}

namespace Tm

variable {A B C X : Ty S} {a b c d e k m n p p' q r s x : Tm S}

theorem noProj_ap (hX : X.NoProj) (hk : k.NoProj) (ha : a.NoProj) (hb : b.NoProj)
    (hq : q.NoProj) :
    (ap X k a b q).NoProj := by
  unfold ap; no_proj []

theorem noProj_runit (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hp : p.NoProj) :
    (runit A a b p).NoProj := by
  unfold runit; no_proj []

theorem noProj_srefl (hA : A.NoProj) (ha : a.NoProj) :
    (srefl A a).NoProj := by
  unfold srefl; no_proj []

theorem noProj_lunit (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hp : p.NoProj) :
    (lunit A a b p).NoProj := by
  unfold lunit; no_proj [noProj_runit ?_ ?_ ?_ ?_]

theorem noProj_onL (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hc : c.NoProj)
    (hp : p.NoProj) :
    (onL A a b c p).NoProj := by
  unfold onL; no_proj []

theorem noProj_onR (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hc : c.NoProj)
    (hq : q.NoProj) :
    (onR A a b c q).NoProj := by
  unfold onR; no_proj []

theorem noProj_onI (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) :
    (onI A a b).NoProj := by
  unfold onI; no_proj []

theorem noProj_compL (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hc : c.NoProj)
    (hp : p.NoProj) (hq : q.NoProj) (hr : r.NoProj) (hs : s.NoProj) :
    (compL A a b c p q r s).NoProj := by
  unfold compL; no_proj [noProj_ap ?_ ?_ ?_ ?_ ?_, noProj_onL ?_ ?_ ?_ ?_ ?_]

theorem noProj_compR (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hc : c.NoProj)
    (hp : p.NoProj) (hq : q.NoProj) (hr : r.NoProj) (hs : s.NoProj) :
    (compR A a b c p q r s).NoProj := by
  unfold compR; no_proj [noProj_ap ?_ ?_ ?_ ?_ ?_, noProj_onR ?_ ?_ ?_ ?_ ?_]

theorem noProj_compI (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hq : q.NoProj)
    (hr : r.NoProj) (hs : s.NoProj) :
    (compI A a b q r s).NoProj := by
  unfold compI; no_proj [noProj_ap ?_ ?_ ?_ ?_ ?_, noProj_onI ?_ ?_ ?_]

theorem noProj_assocRefl (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hc : c.NoProj)
    (hp : p.NoProj) (hq : q.NoProj) :
    (assocRefl A a b c p q).NoProj := by
  unfold assocRefl; no_proj [noProj_runit ?_ ?_ ?_ ?_, noProj_compL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_]

theorem noProj_assoc (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hc : c.NoProj)
    (hd : d.NoProj) (hp : p.NoProj) (hq : q.NoProj) (hr : r.NoProj) :
    (assoc A a b c d p q r).NoProj := by
  unfold assoc; no_proj [noProj_assocRefl ?_ ?_ ?_ ?_ ?_ ?_]

theorem noProj_rinvRefl (hA : A.NoProj) (ha : a.NoProj) :
    (rinvRefl A a).NoProj := by
  unfold rinvRefl
  no_proj [noProj_runit ?_ ?_ ?_ ?_, noProj_srefl ?_ ?_, noProj_compL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_]

theorem noProj_rinv (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hp : p.NoProj) :
    (rinv A a b p).NoProj := by
  unfold rinv; no_proj [noProj_rinvRefl ?_ ?_]

theorem noProj_linv (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hp : p.NoProj) :
    (linv A a b p).NoProj := by
  unfold linv linvRefl; no_proj [noProj_runit ?_ ?_ ?_ ?_, noProj_srefl ?_ ?_]

theorem noProj_transportBack (hA : A.NoProj) (hC : C.NoProj) (ha : a.NoProj) (hb : b.NoProj)
    (hp : p.NoProj) (hn : n.NoProj) :
    (transportBack A C a b p n).NoProj := by
  unfold transportBack; no_proj []

theorem noProj_transportMap (hC : C.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hp : p.NoProj)
    (hm : m.NoProj) (hn : n.NoProj) (hr : r.NoProj) :
    (transportMap C a b p m n r).NoProj := by
  unfold transportMap; no_proj []

theorem noProj_backForthRefl (hA : A.NoProj) (hC : C.NoProj) (ha : a.NoProj) (hm : m.NoProj) :
    (backForthRefl A C a m).NoProj := by
  unfold backForthRefl
  no_proj [noProj_transportBack ?_ ?_ ?_ ?_ ?_ ?_, noProj_transportMap ?_ ?_ ?_ ?_ ?_ ?_ ?_]

theorem noProj_backForth (hA : A.NoProj) (hC : C.NoProj) (ha : a.NoProj) (hb : b.NoProj)
    (hp : p.NoProj) (hm : m.NoProj) :
    (backForth A C a b p m).NoProj := by
  unfold backForth
  no_proj [noProj_transportBack ?_ ?_ ?_ ?_ ?_ ?_, noProj_backForthRefl ?_ ?_ ?_ ?_]

theorem noProj_onSnd (hk : k.NoProj) (ha : a.NoProj) :
    (onSnd k a).NoProj := by
  unfold onSnd; no_proj []

theorem noProj_onFst (hB : B.NoProj) (hk : k.NoProj) (ha : a.NoProj) (hx : x.NoProj) :
    (onFst B k a x).NoProj := by
  unfold onFst; no_proj []

theorem noProj_at₂ (hk : k.NoProj) (ha : a.NoProj) (hb : b.NoProj) :
    (at₂ k a b).NoProj := by
  unfold at₂; no_proj []

theorem noProj_pairVars (hB : B.NoProj) :
    (pairVars B).NoProj := by
  unfold pairVars; no_proj []

theorem noProj_map₂ (hX : X.NoProj) (hB : B.NoProj) (hk : k.NoProj) (ha : a.NoProj)
    (hb : b.NoProj) (hp : p.NoProj) (hm : m.NoProj) (hn : n.NoProj) (hq : q.NoProj) :
    (map₂ X B k a b p m n q).NoProj := by
  unfold map₂; no_proj [noProj_onSnd ?_ ?_, noProj_onFst ?_ ?_ ?_ ?_, noProj_at₂ ?_ ?_ ?_]

theorem noProj_symmSymmRefl (hA : A.NoProj) (ha : a.NoProj) :
    (symmSymmRefl A a).NoProj := by
  unfold symmSymmRefl; no_proj [noProj_srefl ?_ ?_, noProj_compI ?_ ?_ ?_ ?_ ?_ ?_]

theorem noProj_symmSymm (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hp : p.NoProj) :
    (symmSymm A a b p).NoProj := by
  unfold symmSymm; no_proj [noProj_symmSymmRefl ?_ ?_]

theorem noProj_forthBack (hA : A.NoProj) (hC : C.NoProj) (ha : a.NoProj) (hb : b.NoProj)
    (hp : p.NoProj) (hn : n.NoProj) :
    (forthBack A C a b p n).NoProj := by
  unfold forthBack
  no_proj [noProj_transportBack ?_ ?_ ?_ ?_ ?_ ?_, noProj_backForth ?_ ?_ ?_ ?_ ?_ ?_,
    noProj_symmSymm ?_ ?_ ?_ ?_]

theorem noProj_apRefl (hX : X.NoProj) (hk : k.NoProj) (ha : a.NoProj) :
    (apRefl X k a).NoProj := by
  unfold apRefl; no_proj []

theorem noProj_naturalRefl (hA : A.NoProj) (hk : k.NoProj) (hm : m.NoProj) (ha : a.NoProj) :
    (naturalRefl A k m a).NoProj := by
  unfold naturalRefl
  no_proj [noProj_ap ?_ ?_ ?_ ?_ ?_, noProj_runit ?_ ?_ ?_ ?_, noProj_lunit ?_ ?_ ?_ ?_,
    noProj_compR ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, noProj_apRefl ?_ ?_ ?_]

theorem noProj_natural (hA : A.NoProj) (hk : k.NoProj) (hm : m.NoProj) (ha : a.NoProj)
    (hb : b.NoProj) (hq : q.NoProj) :
    (natural A k m a b q).NoProj := by
  unfold natural; no_proj [noProj_ap ?_ ?_ ?_ ?_ ?_, noProj_naturalRefl ?_ ?_ ?_ ?_]

theorem noProj_cancelInv (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hc : c.NoProj)
    (hp : p.NoProj) (hq : q.NoProj) :
    (cancelInv A a b c p q).NoProj := by
  unfold cancelInv
  no_proj [noProj_runit ?_ ?_ ?_ ?_, noProj_compL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    noProj_assoc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, noProj_rinv ?_ ?_ ?_ ?_]

theorem noProj_cancelRight (hA : A.NoProj) (ha : a.NoProj) (hb : b.NoProj) (hc : c.NoProj)
    (hp : p.NoProj) (hp' : p'.NoProj) (hq : q.NoProj) (he : e.NoProj) :
    (cancelRight A a b c p p' q e).NoProj := by
  unfold cancelRight
  no_proj [noProj_compR ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, noProj_cancelInv ?_ ?_ ?_ ?_ ?_ ?_]

theorem noProj_splitFst (hA : A.NoProj) (hB : B.NoProj) (hs : s.NoProj) :
    (splitFst A B s).NoProj := by
  unfold splitFst; no_proj []

theorem noProj_splitFstBeta (hA : A.NoProj) (hB : B.NoProj) (ha : a.NoProj) (hb : b.NoProj) :
    (splitFstBeta A B a b).NoProj := by
  unfold splitFstBeta; no_proj []

theorem noProj_splitSndTy (hA : A.NoProj) (hB : B.NoProj) :
    (splitSndTy A B).NoProj := by
  unfold splitSndTy; no_proj [noProj_splitFst ?_ ?_ ?_]

theorem noProj_splitSndCase (hA : A.NoProj) (hB : B.NoProj) :
    (splitSndCase A B).NoProj := by
  unfold splitSndCase
  no_proj [noProj_transportBack ?_ ?_ ?_ ?_ ?_ ?_, noProj_pairVars ?_, noProj_splitFst ?_ ?_ ?_,
    noProj_splitFstBeta ?_ ?_ ?_ ?_]

theorem noProj_splitSnd (hA : A.NoProj) (hB : B.NoProj) (hs : s.NoProj) :
    (splitSnd A B s).NoProj := by
  unfold splitSnd; no_proj [noProj_splitSndTy ?_ ?_, noProj_splitSndCase ?_ ?_]

theorem noProj_splitSndBeta (hA : A.NoProj) (hB : B.NoProj) (ha : a.NoProj) (hb : b.NoProj) :
    (splitSndBeta A B a b).NoProj := by
  unfold splitSndBeta
  no_proj [noProj_transportBack ?_ ?_ ?_ ?_ ?_ ?_, noProj_transportMap ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    noProj_forthBack ?_ ?_ ?_ ?_ ?_ ?_, noProj_splitFst ?_ ?_ ?_, noProj_splitFstBeta ?_ ?_ ?_ ?_,
    noProj_splitSndTy ?_ ?_, noProj_splitSndCase ?_ ?_, noProj_splitSnd ?_ ?_ ?_]

theorem noProj_splitPair (hA : A.NoProj) (hB : B.NoProj) (hs : s.NoProj) :
    (splitPair A B s).NoProj := by
  unfold splitPair; no_proj [noProj_splitFst ?_ ?_ ?_, noProj_splitSnd ?_ ?_ ?_]

theorem noProj_splitPairBeta (hA : A.NoProj) (hB : B.NoProj) (ha : a.NoProj) (hb : b.NoProj) :
    (splitPairBeta A B a b).NoProj := by
  unfold splitPairBeta
  no_proj [noProj_pairVars ?_, noProj_map₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, noProj_splitFst ?_ ?_ ?_,
    noProj_splitFstBeta ?_ ?_ ?_ ?_, noProj_splitSnd ?_ ?_ ?_, noProj_splitSndBeta ?_ ?_ ?_ ?_]

theorem noProj_splitPairTy (hA : A.NoProj) (hB : B.NoProj) :
    (splitPairTy A B).NoProj := by
  unfold splitPairTy; no_proj [noProj_splitPair ?_ ?_ ?_]

theorem noProj_splitPairCase (hA : A.NoProj) (hB : B.NoProj) :
    (splitPairCase A B).NoProj := by
  unfold splitPairCase; no_proj [noProj_splitPairBeta ?_ ?_ ?_ ?_]

theorem noProj_splitPairEta (hA : A.NoProj) (hB : B.NoProj) (hs : s.NoProj) :
    (splitPairEta A B s).NoProj := by
  unfold splitPairEta; no_proj [noProj_splitPairTy ?_ ?_, noProj_splitPairCase ?_ ?_]

theorem noProj_splitTriangle (hA : A.NoProj) (hB : B.NoProj) (hs : s.NoProj) :
    (splitTriangle A B s).NoProj := by
  unfold splitTriangle
  no_proj [noProj_ap ?_ ?_ ?_ ?_ ?_, noProj_natural ?_ ?_ ?_ ?_ ?_ ?_,
    noProj_cancelRight ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, noProj_splitFst ?_ ?_ ?_,
    noProj_splitSnd ?_ ?_ ?_, noProj_splitPair ?_ ?_ ?_, noProj_splitPairBeta ?_ ?_ ?_ ?_,
    noProj_splitPairTy ?_ ?_, noProj_splitPairCase ?_ ?_, noProj_splitPairEta ?_ ?_ ?_]

end Tm

namespace Exp

theorem NoProj.domTy {T : Ty S} (h : T.NoProj) : T.domTy.NoProj := by
  cases T with
  | sig | pi => exact h.1
  | _ => trivial

theorem NoProj.codTy {T : Ty S} (h : T.NoProj) : T.codTy.NoProj := by
  cases T with
  | sig | pi => exact h.2
  | _ => trivial

/-- The translation of `t` and its type have no projections. -/
def OutNoProj (t : Exp S k) : Prop :=
  ∀ E : Nat → Ty S, (∀ i, (E i).NoProj) → (t.unproj E).NoProj ∧ (t.unprojAux E).2.NoProj

theorem OutNoProj.fst {t : Exp S k} {E : Nat → Ty S} (h : t.OutNoProj) (hE : ∀ i, (E i).NoProj) :
    (t.unprojAux E).1.NoProj := (h E hE).1

theorem OutNoProj.snd {t : Exp S k} {E : Nat → Ty S} (h : t.OutNoProj) (hE : ∀ i, (E i).NoProj) :
    (t.unprojAux E).2.NoProj := (h E hE).2

theorem noProj_extTys {A : Ty S} {E : Nat → Ty S} (hA : A.NoProj) (hE : ∀ i, (E i).NoProj) :
    ∀ i, (extTys A E i).NoProj
  | 0 => (noProj_wk _).2 hA
  | i + 1 => (noProj_wk _).2 (hE i)

set_option maxHeartbeats 2000000 in
theorem outNoProj (t : Exp S k) : t.OutNoProj := by
  induction t with
  | var i => exact fun E hE => ⟨trivial, hE i⟩
  | _ =>
    intro E hE
    simp only [unproj, unprojAux]
    no_proj [Tm.noProj_splitFst ?_ ?_ ?_, Tm.noProj_splitFstBeta ?_ ?_ ?_ ?_,
      Tm.noProj_splitSnd ?_ ?_ ?_, Tm.noProj_splitSndBeta ?_ ?_ ?_ ?_,
      Tm.noProj_splitPair ?_ ?_ ?_, Tm.noProj_splitPairBeta ?_ ?_ ?_ ?_,
      Tm.noProj_splitPairEta ?_ ?_ ?_, Tm.noProj_splitTriangle ?_ ?_ ?_,
      Tm.noProj_ap ?_ ?_ ?_ ?_ ?_, Tm.noProj_values ?_ ?_ ?_ ?_ ?_,
      Tm.noProj_extEta ?_ ?_ ?_ ?_ ?_ ?_, Tm.noProj_extEtaBeta ?_ ?_ ?_ ?_ ?_ ?_,
      Tm.noProj_valueAt ?_ ?_ ?_ ?_ ?_, Tm.noProj_reflFam ?_ ?_ ?_,
      Tm.noProj_valueRuleRefl ?_ ?_ ?_ ?_, Tm.noProj_unpackEta ?_ ?_,
      noProj_quote _, Exp.NoProj.domTy ?_, Exp.NoProj.codTy ?_, Exp.OutNoProj.fst ?_ ?_,
      Exp.OutNoProj.snd ?_ ?_, Exp.noProj_extTys ?_ ?_]

/-- **The translation has no projections.** -/
theorem noProj_unproj (t : Exp S k) {E : Nat → Ty S} (hE : ∀ i, (E i).NoProj) :
    (t.unproj E).NoProj := (t.outNoProj E hE).1

end Exp

theorem Ctx.noProj_ctxTys : ∀ {Γ : Ctx S}, Ctx.NoProj Γ → ∀ i, (ctxTys Γ i).NoProj
  | [], _ => fun _ => trivial
  | _ :: _, h => Exp.noProj_extTys (Ctx.noProj_cons.1 h).1 (noProj_ctxTys (Ctx.noProj_cons.1 h).2)

theorem Ctx.noProj_unproj : ∀ Γ : Ctx S, Ctx.NoProj (Ctx.unproj Γ)
  | [] => fun _ h => nomatch h
  | A :: Γ => Ctx.noProj_cons.2 ⟨A.noProj_unproj (noProj_ctxTys (noProj_unproj Γ)), noProj_unproj Γ⟩

theorem Ctx.noProj_tys (Γ : Ctx S) (i : Nat) : (Ctx.tys Γ i).NoProj :=
  noProj_ctxTys (noProj_unproj Γ) i

/-- **The calculus without projections proves the translation of every judgement** of the calculus
with projections. -/
theorem Derivable.unproj (hP : S.Split) (hT : ¬ S.TriangleAll) {Γ : Ctx S} {a : Tm S} {A : Ty S}
    (h : Derivable R (tm Γ a A)) : SplitOnly.Derivable R
      (tm (Ctx.unproj Γ) (a.unproj (Ctx.tys Γ)) (A.unproj (Ctx.tys Γ))) :=
  (SplitOnly.Derivable.of_noProj (Ctx.noProj_unproj Γ) (a.noProj_unproj (Ctx.noProj_tys Γ))
    (unprojs hP hT h).2).2

end ComputationalPaths.DependentPath
