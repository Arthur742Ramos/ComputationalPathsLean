/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Values

/-!
# The values of the expansion path

The expansion path of a path `p` between functions goes from the extensionality path of the values
of `p` to `p`.  In the model it is given at every element by the path `un w` from the computed
value `mv w` of `Tm.map` to the path `w` itself.

* `mv`, `un`, `unT`: the computed value, the path from it, and the same path with a twist.
* `tri`: **the square for the triangle law**, a path between the two ways from `mv (mv w)` to
  `mv w`.  It is natural in `w`.
* `sext₂`: a path between two extensionality paths from paths between their values.
* `Tw.twists`: a twist of the base gives one of the paths `un` at every element.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
variable {K L M N : St}

section
variable {W : T.{u} K}

/-- A path with other names for its ends. -/
def recast {a a' b b' : Sec W.fm.toPre} (h : a = a') (h' : b = b')
    (s : Sec (W.path a b).fm.toPre) : Sec (W.path a' b').fm.toPre where
  val := fun x => ⟨(s.val x).1, (s.val x).2.1.trans (congrArg (fun a => a.val x) h),
    (s.val x).2.2.trans (congrArg (fun a => a.val x) h')⟩
  res := fun f x => by
    have h := congrArg Subtype.val (s.res f x)
    exact Subtype.ext h

theorem recast_dv {a a' b b' : Sec W.fm.toPre} (h : a = a') (h' : b = b')
    (s : Sec (W.path a b).fm.toPre) : Dv.mk _ (recast h h' s) = ⟨_, s⟩ := by
  subst h; subst h'; rfl

/-- A path between paths with another name for the end of the paths. -/
def recast₂ {a b b' : Sec W.fm.toPre} (h : b = b') {s t : Sec (W.path a b).fm.toPre}
    (z : Sec ((W.path a b).path s t).fm.toPre) :
    Sec ((W.path a b').path (recast rfl h s) (recast rfl h t)).fm.toPre where
  val := fun x => ⟨⟨(z.val x).1.1, (z.val x).1.2.1,
      (z.val x).1.2.2.trans (congrArg (fun a => a.val (x ∘ pr)) h)⟩,
    by have h := congrArg Subtype.val (z.val x).2.1; exact Subtype.ext h,
    by have h := congrArg Subtype.val (z.val x).2.2; exact Subtype.ext h⟩
  res := fun f x => by
    have h := congrArg (fun p => p.1.1) (z.res f x)
    exact Subtype.ext (Subtype.ext h)

theorem recast₂_dv {a b b' : Sec W.fm.toPre} (h : b = b') {s t : Sec (W.path a b).fm.toPre}
    (z : Sec ((W.path a b).path s t).fm.toPre) : Dv.mk _ (recast₂ h z) = ⟨_, z⟩ := by
  subst h; rfl

/-- The computed value of `Tm.map` for the path `w`. -/
noncomputable def mv {a b : Sec W.fm.toPre} (w : Sec (W.path a b).fm.toPre) :
    Sec (W.path a b).fm.toPre :=
  recast (W := W) rfl (line_right (X := W.fm) w)
    (Fm.tr ((W.sub pr).path (a.sub pr) (line (X := W.fm) w)).fm ((conn w).sub (side false id)))

theorem mv_dv {a b : Sec W.fm.toPre} (w : Sec (W.path a b).fm.toPre) :
    str ((W.sub pr).path (a.sub pr) (line (X := W.fm) w)) ((conn w).sub (side false id)) =
      ⟨_, mv w⟩ :=
  (recast_dv (W := W) (a' := a) (b' := b) rfl (line_right (X := W.fm) w) _).symm

theorem mv_sub {a b : Sec W.fm.toPre} (w : Sec (W.path a b).fm.toPre) (f : L → K) :
    (mv w).sub f = mv (W := W.sub f) (a := a.sub f) (b := b.sub f) (w.sub f) := rfl

/-- The path from the computed value to the path itself. -/
noncomputable def un {a b : Sec W.fm.toPre} (w : Sec (W.path a b).fm.toPre) :
    Sec ((W.path a b).path (mv w) w).fm.toPre :=
  recast (W := W.path a b) rfl
    (Dv.inj ((recast_dv (W := W) rfl (line_right (X := W.fm) w) _).trans (conn_right w)))
    (recast₂ (line_right (X := W.fm) w)
      (Fm.trp ((W.sub pr).path (a.sub pr) (line (X := W.fm) w)).fm (conn w)))

theorem un_dv {a b : Sec W.fm.toPre} (w : Sec (W.path a b).fm.toPre) : unm w = ⟨_, un w⟩ :=
  ((recast_dv (W := W.path a b) (a' := mv w) (b' := w) rfl _ _).trans
    (recast₂_dv (W := W) (b' := b) (line_right (X := W.fm) w) _)).symm

theorem un_sub {a b : Sec W.fm.toPre} (w : Sec (W.path a b).fm.toPre) (f : L → K) :
    (un w).sub f = un (W := W.sub f) (a := a.sub f) (b := b.sub f) (w.sub f) := rfl
/-- The other direction of the last coordinate. -/
def flip (y : St.dbl K) : St.dbl K := (y.1, !y.2)

/-- The path in the other direction. -/
noncomputable def pinv {a b : Sec W.fm.toPre} (p : Sec (W.path a b).fm.toPre) :
    Sec (W.path b a).fm.toPre :=
  ofLine (X := W.fm) ((line (X := W.fm) p).sub flip) (line_right (X := W.fm) p)
    (line_left (X := W.fm) p)

theorem pinv_sub {a b : Sec W.fm.toPre} (p : Sec (W.path a b).fm.toPre) (f : L → K) :
    (pinv p).sub f = pinv (W := W.sub f) (a := a.sub f) (b := b.sub f) (p.sub f) := rfl

/-- The computed value of `Tm.trans`. -/
noncomputable def tr' {a b c : Sec W.fm.toPre} (q : Sec (W.path a b).fm.toPre)
    (p : Sec (W.path b c).fm.toPre) : Sec (W.path a c).fm.toPre :=
  recast (W := W) rfl (line_right (X := W.fm) p)
    (Fm.tr ((W.sub pr).path (a.sub pr) (line (X := W.fm) p)).fm
      (recast (W := W) (a := a) rfl (line_left (X := W.fm) p).symm q))

theorem tr'_sub {a b c : Sec W.fm.toPre} (q : Sec (W.path a b).fm.toPre)
    (p : Sec (W.path b c).fm.toPre) (f : L → K) : (tr' q p).sub f =
      tr' (W := W.sub f) (a := a.sub f) (b := b.sub f) (c := c.sub f) (q.sub f) (p.sub f) := rfl

/-- Composition with a constant path. -/
noncomputable def runit {a b : Sec W.fm.toPre} (q : Sec (W.path a b).fm.toPre) :
    Sec ((W.path a b).path (tr' q (kon b)) q).fm.toPre :=
  recast (W := W.path a b) rfl (Sec.ext rfl)
    (recast₂ (line_right (X := W.fm) (kon b))
      (Fm.trp ((W.sub pr).path (a.sub pr) (line (X := W.fm) (kon b))).fm
        (recast (W := W.sub pr) (a := a.sub pr) (b := b.sub pr) rfl
          (line_const (X := W.fm) b).symm (q.sub pr))))

theorem runit_sub {a b : Sec W.fm.toPre} (q : Sec (W.path a b).fm.toPre) (f : L → K) :
    (runit q).sub f = runit (W := W.sub f) (a := a.sub f) (b := b.sub f) (q.sub f) := rfl

theorem path_ext {a b : Sec W.fm.toPre} {p q : Sec (W.path a b).fm.toPre}
    (h : line (X := W.fm) p = line (X := W.fm) q) : p = q := by
  rw [← ofLine_line (X := W.fm) p, ← ofLine_line (X := W.fm) q]
  refine Sec.ext (Subtype.ext ?_)
  exact congrArg (fun s => s.val (up id)) h

/-! ## The square -/

/-- The value of `mv` along a path. -/
noncomputable def mvl {a b : Sec W.fm.toPre} {w w' : Sec (W.path a b).fm.toPre}
    (U : Sec ((W.path a b).path w w').fm.toPre) :
    Sec ((W.path a b).path (mv w) (mv w')).fm.toPre :=
  ofLine (X := (W.path a b).fm)
    (mv (W := W.sub pr) (a := a.sub pr) (b := b.sub pr) (line (X := (W.path a b).fm) U))
    (congrArg mv (line_left (X := (W.path a b).fm) U))
    (congrArg mv (line_right (X := (W.path a b).fm) U))

theorem mvl_sub {a b : Sec W.fm.toPre} {w w' : Sec (W.path a b).fm.toPre}
    (U : Sec ((W.path a b).path w w').fm.toPre) (f : L → K) :
    (mvl U).sub f = mvl (W := W.sub f) (a := a.sub f) (b := b.sub f) (w := w.sub f)
      (w' := w'.sub f) (U.sub f) := rfl

end

/-- The first side of the filling. -/
def m₁ (y : St.dbl (St.dbl K)) : St.dbl (St.dbl K) := ((y.1.1, y.2), y.1.2 && y.2)
/-- The second side of the filling. -/
def m₂ (y : St.dbl (St.dbl K)) : St.dbl (St.dbl K) := ((y.1.1, y.1.2 && y.2), y.2)

theorem m₁_left : (m₁ ∘ side false id : St.dbl K → _) = side false id ∘ side false id ∘ pr :=
  funext fun _ => Prod.ext rfl (Bool.and_false _)
theorem m₂_left : (m₂ ∘ side false id : St.dbl K → _) = side false id ∘ side false id ∘ pr :=
  funext fun _ => Prod.ext (Prod.ext rfl (Bool.and_false _)) rfl
theorem m₁_right : (m₁ ∘ side true id : St.dbl K → _) = up (side true id) :=
  funext fun _ => Prod.ext rfl (Bool.and_true _)
theorem m₂_right : (m₂ ∘ side true id : St.dbl K → _) = side true id :=
  funext fun _ => Prod.ext (Prod.ext rfl (Bool.and_true _)) rfl

theorem sub_heq {X : T.{u} K} (s : Sec X.fm.toPre) {f g : L → K} (h : f = g) :
    HEq (s.sub f) (s.sub g) := by subst h; rfl

/-- A square in `X` in which two adjacent sides are the line `l`, and the other two are the paths
`p` and `q`. -/
structure Sides (X : T.{u} K) where
  c : Sec X.fm.toPre
  d : Sec X.fm.toPre
  l : Sec (X.sub (pr : St.dbl K → K)).fm.toPre
  p : Sec (X.path c d).fm.toPre
  q : Sec (X.path c d).fm.toPre
  S : Sec (X.sub (pr ∘ pr : St.dbl (St.dbl K) → K)).fm.toPre
  hl : l.sub (side false id) = d
  hp : S.sub (side false id) = line (X := X.fm) p
  hq : S.sub (up (side false id)) = line (X := X.fm) q
  h₁ : S.sub (side true id) = l
  h₂ : S.sub (up (side true id)) = l

namespace Sides
variable {X : T.{u} K} (D : Sides X)

/-- Change of stage. -/
@[reducible] noncomputable def sub (f : L → K) : Sides (X.sub f) where
  c := D.c.sub f
  d := D.d.sub f
  l := D.l.sub (up f)
  p := D.p.sub f
  q := D.q.sub f
  S := D.S.sub (up (up f))
  hl := congrArg (fun s => Sec.sub s f) D.hl
  hp := congrArg (fun s => Sec.sub s (up f)) D.hp
  hq := congrArg (fun s => Sec.sub s (up f)) D.hq
  h₁ := congrArg (fun s => Sec.sub s (up f)) D.h₁
  h₂ := congrArg (fun s => Sec.sub s (up f)) D.h₂

theorem corner : D.S.sub (side false id ∘ side false id ∘ pr : St.dbl K → St.dbl (St.dbl K)) =
    D.c.sub pr :=
  congrArg (fun s : Sec (X.sub (pr : St.dbl K → K)).fm.toPre => s.sub (side false id ∘ pr)) D.hp
    |>.trans (congrArg (fun s : Sec X.fm.toPre => s.sub pr) (line_left (X := X.fm) D.p))

theorem s₁_left : (D.S.sub m₁).sub (side false id) = D.c.sub pr :=
  have h : HEq ((D.S.sub m₁).sub (side false id)) (D.S.sub (side false id ∘ side false id ∘ pr)) :=
    sub_heq D.S m₁_left
  (eq_of_heq h).trans D.corner
theorem s₂_left : (D.S.sub m₂).sub (side false id) = D.c.sub pr :=
  have h : HEq ((D.S.sub m₂).sub (side false id)) (D.S.sub (side false id ∘ side false id ∘ pr)) :=
    sub_heq D.S m₂_left
  (eq_of_heq h).trans D.corner
theorem s₁_right : (D.S.sub m₁).sub (side true id) = D.l :=
  have h : HEq ((D.S.sub m₁).sub (side true id)) (D.S.sub (up (side true id))) :=
    sub_heq D.S m₁_right
  (eq_of_heq h).trans D.h₂
theorem s₂_right : (D.S.sub m₂).sub (side true id) = D.l :=
  have h : HEq ((D.S.sub m₂).sub (side true id)) (D.S.sub (side true id)) :=
    sub_heq D.S m₂_right
  (eq_of_heq h).trans D.h₁

/-- The type of the paths in the filling. -/
@[reducible] noncomputable def Q : T.{u} (St.dbl K) :=
  (X.sub (pr : St.dbl K → K)).path (D.c.sub pr) D.l

/-- The first side. -/
noncomputable def s₁ : Sec D.Q.fm.toPre :=
  ofLine (X := (X.sub (pr : St.dbl K → K)).fm) (D.S.sub m₁) D.s₁_left D.s₁_right

/-- The second side. -/
noncomputable def s₂ : Sec D.Q.fm.toPre :=
  ofLine (X := (X.sub (pr : St.dbl K → K)).fm) (D.S.sub m₂) D.s₂_left D.s₂_right

theorem s_top : D.s₁.sub (side true id) = D.s₂.sub (side true id) := rfl

theorem s₁_bot : recast (W := X) rfl D.hl (D.s₁.sub (side false id)) = D.p :=
  path_ext (W := X) ((line_ofLine (X := X.fm) (D.S.sub (side false id)) (a := D.c) (b := D.d)
    ((congrArg (fun s => Sec.sub s (side false id)) D.hp).trans (line_left (X := X.fm) D.p))
    ((congrArg (fun s => Sec.sub s (side true id)) D.hp).trans (line_right (X := X.fm) D.p))).trans
      D.hp)

theorem s₂_bot : recast (W := X) rfl D.hl (D.s₂.sub (side false id)) = D.q :=
  path_ext (W := X) ((line_ofLine (X := X.fm) (D.S.sub (up (side false id))) (a := D.c) (b := D.d)
    ((congrArg (fun s => Sec.sub s (side false id)) D.hq).trans (line_left (X := X.fm) D.q))
    ((congrArg (fun s => Sec.sub s (side true id)) D.hq).trans (line_right (X := X.fm) D.q))).trans
      D.hq)

/-- **The path between the two paths**, by composition. -/
noncomputable def fill : Sec ((X.path D.c D.d).path D.p D.q).fm.toPre :=
  recast (W := X.path D.c D.d) D.s₁_bot D.s₂_bot
    (recast₂ (W := X) D.hl
      (Fm.tr ((D.Q.path D.s₁ D.s₂).sub flip).fm (recast (W := D.Q.sub (side true id))
        (a := D.s₁.sub (side true id)) (a' := D.s₁.sub (side true id))
        (b := D.s₁.sub (side true id)) (b' := D.s₂.sub (side true id)) rfl D.s_top
        (kon (X := D.Q.sub (side true id)) (D.s₁.sub (side true id))))))

theorem fill_sub (f : L → K) : D.fill.sub f = (D.sub f).fill := rfl
end Sides

section
variable {W : T.{u} K} {a b : Sec W.fm.toPre}

/-- The path `un w`, twisted. -/
noncomputable def unT (t : Act (W.path a b).fm) (w : Sec (W.path a b).fm.toPre) :
    Sec ((W.path a b).path (mv w) w).fm.toPre := t.path (un w)

theorem line_un {w' : Sec (W.path a b).fm.toPre} (e : Bool)
    {l : Sec ((W.path a b).sub (pr : St.dbl K → K)).fm.toPre} (h : l.sub (side e id) = w') :
    (line (X := ((W.path a b).sub pr).fm) (un (W := W.sub pr) (a := a.sub pr) (b := b.sub pr)
      l)).sub (up (side e id)) = line (X := (W.path a b).fm) (un w') := by
  subst h; rfl

theorem on_side (t : Act (W.path a b).fm) (e : Bool)
    (s : Sec ((W.path a b).sub (pr ∘ pr : St.dbl (St.dbl K) → K)).fm.toPre) :
    ((t.sub (pr ∘ pr : St.dbl (St.dbl K) → K)).on (fun y => y.2) s).sub (side e id) =
      s.sub (side e id) :=
  Act.on_const (X := ((W.path a b).sub (pr : St.dbl K → K)).fm) (t.sub (pr : St.dbl K → K))
    (fun _ => e) (fun _ _ => rfl) (s.sub (side e id))

theorem side_unT (t : Act (W.path a b).fm) (e : Bool)
    {w' : Sec (W.path a b).fm.toPre} {l : Sec ((W.path a b).sub (pr : St.dbl K → K)).fm.toPre}
    (h : l.sub (side e id) = w') :
    (((t.sub (pr ∘ pr : St.dbl (St.dbl K) → K)).on (fun y => y.2)
      (line (X := ((W.path a b).sub pr).fm) (un (W := W.sub pr) (a := a.sub pr) (b := b.sub pr)
        l))).sub (up (side e id)) : Sec ((W.path a b).sub (pr : St.dbl K → K)).fm.toPre) =
      line (X := (W.path a b).fm) (unT t w') :=
  (congrArg ((t.sub (pr : St.dbl K → K)).on fun y => y.2) (line_un e h)).trans
    (t.line_path (un w')).symm

/-- The square for the path `unT t w`.  The twist runs along the second coordinate, so it is the
same at both ends of the first one. -/
@[reducible] noncomputable def unSides (t : Act (W.path a b).fm) (w : Sec (W.path a b).fm.toPre) :
    Sides (W.path a b) where
  c := mv (mv w)
  d := mv w
  l := line (X := (W.path a b).fm) (unT t w)
  p := mvl (unT t w)
  q := unT t (mv w)
  S := (t.sub (pr ∘ pr : St.dbl (St.dbl K) → K)).on (fun y => y.2)
    (line (X := ((W.path a b).sub pr).fm) (un (W := W.sub pr) (a := a.sub pr) (b := b.sub pr)
      (line (X := (W.path a b).fm) (unT t w))))
  hl := line_left (X := (W.path a b).fm) (unT t w)
  hp := (on_side t false _).trans
    ((line_left (X := ((W.path a b).sub pr).fm) _).trans
      (line_ofLine (X := (W.path a b).fm) _ _ _).symm)
  hq := side_unT t false (line_left (X := (W.path a b).fm) (unT t w))
  h₁ := (on_side t true _).trans
    (line_right (X := ((W.path a b).sub pr).fm) _)
  h₂ := side_unT t true (line_right (X := (W.path a b).fm) (unT t w))

theorem Sides.ext_S {X : T.{u} K} {D E : Sides X} (hc : D.c = E.c) (hd : D.d = E.d)
    (hl : D.l = E.l) (hp : HEq D.p E.p) (hq : HEq D.q E.q) (hS : D.S = E.S) : D = E := by
  rcases D with ⟨c, d, l, p, q, S, _, _, _, _, _⟩
  rcases E with ⟨c', d', l', p', q', S', _, _, _, _, _⟩
  dsimp only at hc hd hl hp hq hS
  subst hc; subst hd; subst hl; subst hS; cases hp; cases hq; rfl

/-- The line of the path `unT t w`, at another stage. -/
theorem line_un_sub (t : Act (W.path a b).fm) (w : Sec (W.path a b).fm.toPre) (f : L → K) :
    (line (X := (W.path a b).fm) (unT t w)).sub (up f) =
      line (X := ((W.sub f).path (a.sub f) (b.sub f)).fm)
        (unT (W := W.sub f) (a := a.sub f) (b := b.sub f) (t.sub f) (w.sub f)) := rfl

/-- The lines of the paths `un`, at another stage. -/
theorem line_un_sub' (t : Act (W.path a b).fm)
    (l : Sec ((W.path a b).sub (pr : St.dbl K → K)).fm.toPre) (f : L → K) :
    ((t.sub (pr ∘ pr : St.dbl (St.dbl K) → K)).on (fun y => y.2)
      (line (X := ((W.path a b).sub pr).fm)
        (un (W := W.sub pr) (a := a.sub pr) (b := b.sub pr) l))).sub (up (up f)) =
    ((t.sub f).sub (pr ∘ pr : St.dbl (St.dbl L) → L)).on (fun y => y.2)
      (line (X := (((W.sub f).path (a.sub f) (b.sub f)).sub pr).fm)
        (un (W := (W.sub f).sub pr) (a := (a.sub f).sub pr) (b := (b.sub f).sub pr)
          (l.sub (up f)))) := rfl

theorem unSides_sub (t : Act (W.path a b).fm) (w : Sec (W.path a b).fm.toPre) (f : L → K) :
    (unSides t w).sub f =
      unSides (W := W.sub f) (a := a.sub f) (b := b.sub f) (t.sub f) (w.sub f) := by
  refine Sides.ext_S rfl rfl (line_un_sub t w f) HEq.rfl HEq.rfl ?_
  refine (line_un_sub' t _ f).trans ?_
  exact congrArg (fun l => ((t.sub f).sub (pr ∘ pr : St.dbl (St.dbl L) → L)).on (fun y => y.2)
    (line (X := (((W.sub f).path (a.sub f) (b.sub f)).sub pr).fm)
      (un (W := (W.sub f).sub pr) (a := (a.sub f).sub pr) (b := (b.sub f).sub pr) l)))
        (line_un_sub t w f)

/-- **The value of the triangle law**: a path from the value of `Tm.map` along `unT t w` to the
composite of `unT t (mv w)` with a constant path. -/
noncomputable def tri (t : Act (W.path a b).fm) (w : Sec (W.path a b).fm.toPre) :
    Sec (((W.path a b).path (mv (mv w)) (mv w)).path (mv (mvl (unT t w)))
      (tr' (unT t (mv w)) (kon (mv w)))).fm.toPre :=
  let P := (W.path a b).path (mv (mv w)) (mv w)
  tr' (W := P) (a := mv (mvl (unT t w))) (b := unT t (mv w))
    (c := tr' (unT t (mv w)) (kon (mv w)))
    (tr' (W := P) (a := mv (mvl (unT t w))) (b := mvl (unT t w)) (c := unT t (mv w))
      (un (W := W.path a b) (mvl (unT t w))) (unSides t w).fill)
    (pinv (W := P) (runit (W := W.path a b) (unT t (mv w))))

/-! ### Change of stage -/

section
variable {W' : T.{u} K} {a' b' : Sec W'.fm.toPre}

theorem path_dv_inj {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.mk _ p = ⟨_, p'⟩) : W = W' ∧ HEq a a' ∧ HEq b b' ∧ HEq p p' := by
  obtain ⟨h₁, h₂, h₃⟩ := T.path_inj (congrArg Dv.ty h)
  subst h₁; cases h₂; cases h₃
  exact ⟨rfl, HEq.rfl, HEq.rfl, heq_of_eq (Dv.inj h)⟩

theorem tr'_congr {c : Sec W.fm.toPre} {c' : Sec W'.fm.toPre} {q : Sec (W.path a b).fm.toPre}
    {p : Sec (W.path b c).fm.toPre} {q' : Sec (W'.path a' b').fm.toPre}
    {p' : Sec (W'.path b' c').fm.toPre} (h : Dv.mk _ q = ⟨_, q'⟩) (k : Dv.mk _ p = ⟨_, p'⟩) :
    Dv.mk _ (tr' q p) = ⟨_, tr' q' p'⟩ := by
  obtain ⟨rfl, h₁, h₂, h₃⟩ := path_dv_inj h
  obtain ⟨-, -, k₂, k₃⟩ := path_dv_inj k
  cases h₁; cases h₂; cases h₃; cases k₂; cases k₃; rfl

theorem pinv_congr {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.mk _ p = ⟨_, p'⟩) : Dv.mk _ (pinv p) = ⟨_, pinv p'⟩ := by
  obtain ⟨rfl, h₁, h₂, h₃⟩ := path_dv_inj h; cases h₁; cases h₂; cases h₃; rfl

theorem mv_congr {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.mk _ p = ⟨_, p'⟩) : Dv.mk _ (mv p) = ⟨_, mv p'⟩ := by
  obtain ⟨rfl, h₁, h₂, h₃⟩ := path_dv_inj h; cases h₁; cases h₂; cases h₃; rfl

theorem un_congr {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.mk _ p = ⟨_, p'⟩) : Dv.mk _ (un p) = ⟨_, un p'⟩ := by
  obtain ⟨rfl, h₁, h₂, h₃⟩ := path_dv_inj h; cases h₁; cases h₂; cases h₃; rfl

theorem runit_congr {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.mk _ p = ⟨_, p'⟩) : Dv.mk _ (runit p) = ⟨_, runit p'⟩ := by
  obtain ⟨rfl, h₁, h₂, h₃⟩ := path_dv_inj h; cases h₁; cases h₂; cases h₃; rfl

theorem tri_congr {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    {t : Act (W.path a b).fm} {t' : Act (W'.path a' b').fm} (ht : HEq t t')
    (h : Dv.mk _ p = ⟨_, p'⟩) : Dv.mk _ (tri t p) = ⟨_, tri t' p'⟩ := by
  obtain ⟨rfl, h₁, h₂, h₃⟩ := path_dv_inj h; cases h₁; cases h₂; cases h₃; cases ht; rfl

theorem unT_congr {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    {t : Act (W.path a b).fm} {t' : Act (W'.path a' b').fm} (ht : HEq t t')
    (h : Dv.mk _ p = ⟨_, p'⟩) : Dv.mk _ (unT t p) = ⟨_, unT t' p'⟩ := by
  obtain ⟨rfl, h₁, h₂, h₃⟩ := path_dv_inj h; cases h₁; cases h₂; cases h₃; cases ht; rfl

theorem mvl_congr {p q : Sec (W.path a b).fm.toPre} {p' q' : Sec (W'.path a' b').fm.toPre}
    {U : Sec ((W.path a b).path p q).fm.toPre} {U' : Sec ((W'.path a' b').path p' q').fm.toPre}
    (h : Dv.mk _ U = ⟨_, U'⟩) : Dv.mk _ (mvl U) = ⟨_, mvl U'⟩ := by
  obtain ⟨k, h₁, h₂, h₃⟩ := path_dv_inj h
  obtain ⟨rfl, k₁, k₂⟩ := T.path_inj k
  cases k₁; cases k₂; cases h₁; cases h₂; cases h₃; rfl
end

/-! For each operation: if the arguments at the stage `L` have the given values, so has the
result. -/

section
variable {f : L → K} {W' : T.{u} L} {a' b' : Sec W'.fm.toPre}

theorem un_at {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.sub ⟨_, p⟩ f = ⟨_, p'⟩) : Dv.sub ⟨_, un p⟩ f = ⟨_, un p'⟩ :=
  (show Dv.sub ⟨_, un p⟩ f = ⟨_, un (W := W.sub f) (a := a.sub f) (b := b.sub f) (p.sub f)⟩
    from rfl).trans (un_congr h)

theorem unT_at {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    {t : Act (W.path a b).fm} {t' : Act (W'.path a' b').fm} (ht : HEq (t.sub f) t')
    (h : Dv.sub ⟨_, p⟩ f = ⟨_, p'⟩) : Dv.sub ⟨_, unT t p⟩ f = ⟨_, unT t' p'⟩ :=
  (show Dv.sub ⟨_, unT t p⟩ f =
    ⟨_, unT (W := W.sub f) (a := a.sub f) (b := b.sub f) (t.sub f) (p.sub f)⟩ from rfl).trans
      (unT_congr ht h)

theorem mv_at {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.sub ⟨_, p⟩ f = ⟨_, p'⟩) : Dv.sub ⟨_, mv p⟩ f = ⟨_, mv p'⟩ :=
  (show Dv.sub ⟨_, mv p⟩ f = ⟨_, mv (W := W.sub f) (a := a.sub f) (b := b.sub f) (p.sub f)⟩
    from rfl).trans (mv_congr h)

theorem runit_at {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.sub ⟨_, p⟩ f = ⟨_, p'⟩) : Dv.sub ⟨_, runit p⟩ f = ⟨_, runit p'⟩ :=
  (show Dv.sub ⟨_, runit p⟩ f =
    ⟨_, runit (W := W.sub f) (a := a.sub f) (b := b.sub f) (p.sub f)⟩ from rfl).trans
      (runit_congr h)

theorem pinv_at {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.sub ⟨_, p⟩ f = ⟨_, p'⟩) : Dv.sub ⟨_, pinv p⟩ f = ⟨_, pinv p'⟩ :=
  (show Dv.sub ⟨_, pinv p⟩ f =
    ⟨_, pinv (W := W.sub f) (a := a.sub f) (b := b.sub f) (p.sub f)⟩ from rfl).trans
      (pinv_congr h)

theorem mvl_at {p q : Sec (W.path a b).fm.toPre} {p' q' : Sec (W'.path a' b').fm.toPre}
    {U : Sec ((W.path a b).path p q).fm.toPre} {U' : Sec ((W'.path a' b').path p' q').fm.toPre}
    (h : Dv.sub ⟨_, U⟩ f = ⟨_, U'⟩) : Dv.sub ⟨_, mvl U⟩ f = ⟨_, mvl U'⟩ :=
  (show Dv.sub ⟨_, mvl U⟩ f = ⟨_, mvl (W := W.sub f) (a := a.sub f) (b := b.sub f)
    (w := p.sub f) (w' := q.sub f) (U.sub f)⟩ from rfl).trans (mvl_congr h)

theorem tr'_at {c : Sec W.fm.toPre} {c' : Sec W'.fm.toPre} {q : Sec (W.path a b).fm.toPre}
    {p : Sec (W.path b c).fm.toPre} {q' : Sec (W'.path a' b').fm.toPre}
    {p' : Sec (W'.path b' c').fm.toPre} (h : Dv.sub ⟨_, q⟩ f = ⟨_, q'⟩)
    (k : Dv.sub ⟨_, p⟩ f = ⟨_, p'⟩) : Dv.sub ⟨_, tr' q p⟩ f = ⟨_, tr' q' p'⟩ :=
  (show Dv.sub ⟨_, tr' q p⟩ f = ⟨_, tr' (W := W.sub f) (a := a.sub f) (b := b.sub f)
    (c := c.sub f) (q.sub f) (p.sub f)⟩ from rfl).trans (tr'_congr h k)

theorem Sides.fill_at {X : T.{u} K} {D : Sides X} {D' : Sides (X.sub f)} (h : D.sub f = D') :
    Dv.sub ⟨_, D.fill⟩ f = ⟨_, D'.fill⟩ := by
  subst h; exact congrArg (Dv.mk _) (D.fill_sub f)
end

theorem tri_sub (t : Act (W.path a b).fm) (w : Sec (W.path a b).fm.toPre) (f : L → K) :
    Dv.sub ⟨_, tri t w⟩ f =
      ⟨_, tri (W := W.sub f) (a := a.sub f) (b := b.sub f) (t.sub f) (w.sub f)⟩ := by
  have h : Dv.sub ⟨_, unT t w⟩ f = ⟨_, unT (W := W.sub f) (a := a.sub f) (b := b.sub f)
    (t.sub f) (w.sub f)⟩ := unT_at HEq.rfl rfl
  have h' : Dv.sub ⟨_, unT t (mv w)⟩ f = ⟨_, unT (t.sub f) (mv (W := W.sub f) (a := a.sub f)
    (b := b.sub f) (w.sub f))⟩ := unT_at HEq.rfl rfl
  unfold tri
  exact tr'_at (tr'_at (un_at (mvl_at h)) (Sides.fill_at (unSides_sub t w f)))
    (pinv_at (runit_at h'))

theorem tri_at {f : L → K} {W' : T.{u} L} {a' b' : Sec W'.fm.toPre}
    {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    {t : Act (W.path a b).fm} {t' : Act (W'.path a' b').fm} (ht : HEq (t.sub f) t')
    (h : Dv.sub ⟨_, p⟩ f = ⟨_, p'⟩) : Dv.sub ⟨_, tri t p⟩ f = ⟨_, tri t' p'⟩ :=
  (tri_sub t p f).trans (tri_congr ht h)
end

/-! ## Functions -/

section
variable {X : T.{u} K} {Y : TFam X}

/-- The value of a function at an element. -/
def atp (φ : Sec (X.pi Y).fm.toPre) (f : L → K) (u : X.el f) : Sec (Y.at' f u).fm.toPre :=
  (Y.at' f u).fm.sec (f := id) ((φ.val f).1 id u)

theorem atp_sub (φ : Sec (X.pi Y).fm.toPre) (f : L → K) (u : X.el f) (g : M → L) :
    Dv.sub ⟨_, atp φ f u⟩ g = ⟨_, atp φ (f ∘ g) (X.fm.res g u)⟩ := by
  refine (Y.dv_sub _ g rfl).trans ?_
  exact congrArg (T.dv _) (((φ.val f).2 id g u _ rfl).trans (sapp_at φ f g _))

/-- Functions with the same values are equal. -/
theorem pi_ext {φ ψ : Sec (X.pi Y).fm.toPre}
    (h : ∀ {L : St} (f : L → K) (u : X.el f), atp φ f u = atp ψ f u) : φ = ψ := by
  refine Sec.ext (Subtype.ext ?_)
  funext L f u
  have k : ∀ φ : Sec (X.pi Y).fm.toPre, (φ.val id).1 f u = (φ.val f).1 id u :=
    fun φ => sapp_at φ id f u
  exact (k φ).trans ((T.dv_inj (congrArg (Dv.mk _) (h f u))).trans (k ψ).symm)

/-- A function from its values. -/
theorem exists_fn (c : ∀ {L : St} (f : L → K) (u : X.el f), Sec (Y.at' f u).fm.toPre)
    (h : ∀ {L M : St} (f : L → K) (u : X.el f) (g : M → L),
      Dv.sub ⟨_, c f u⟩ g = ⟨_, c (f ∘ g) (X.fm.res g u)⟩) :
    ∃ φ : Sec (X.pi Y).fm.toPre, ∀ {L : St} (f : L → K) (u : X.el f), atp φ f u = c f u := by
  refine ⟨⟨fun x => ⟨fun f u => (c (x ∘ f) u).val id, fun f g u u' k => ?_⟩, fun f x => rfl⟩,
    fun f u => (c f u).sec_val id⟩
  refine rs_of k ?_
  subst k
  exact h _ u g
end

section
variable {X : T.{u} K} {Y : TFam X} {φ ψ : Sec (X.pi Y).fm.toPre}

/-- A twist of the types of a family. -/
structure Twists (Y : TFam X) where
  at' : ∀ {L : St} (f : L → K) (u : X.el f), Act (Y.at' f u).fm
  nat : ∀ {L M : St} (f : L → K) (u : X.el f) (g : M → L),
    HEq ((at' f u).sub g) (at' (f ∘ g) (X.fm.res g u))

/-- Change of stage. -/
@[reducible] def Twists.sub {Y : TFam X} (t : Twists Y) (f : L → K) :
    Twists (X := X.sub f) (Y.sub f) where
  at' := fun g u => t.at' (f ∘ g) u
  nat := fun g u h => t.nat (f ∘ g) u h

theorem Twists.at_sec {Y : TFam X} (t : Twists Y) (a : Sec X.fm.toPre) (f : L → K) :
    HEq ((t.at' id (a.val id)).sub f) (t.at' f (a.val f)) :=
  (t.nat id (a.val id) f).trans (congr_arg_heq (t.at' f) (a.res f id))

/-- No twist. -/
@[reducible] def Twists.one (Y : TFam X) : Twists Y where
  at' := fun f u => .one (Y.at' f u).fm
  nat := fun f u g => by
    change HEq (Act.one ((Y.at' f u).sub g).fm) _
    rw [Y.nat g f u]

/-- `H` consists of the twisted paths `un` at the values of `η`. -/
def IsUn (t : Twists (pathFam Y φ ψ)) {η' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    (H : Sec (X.pi (pathFam (pathFam Y φ ψ) η' η)).fm.toPre) : Prop :=
  ∀ {L : St} (f : L → K) (u : X.el f), Dv.mk _ (atp H f u) =
    ⟨_, unT (W := Y.at' f u) (t.at' f u) (atp η f u)⟩

/-- The values of the line of an extensionality path. -/
theorem atp_line_sext (η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre) (f : L → St.dbl K)
    (u : X.el (pr ∘ f)) : atp (Y := Y.sub pr) (line (X := (X.pi Y).fm) (sext η)) f u =
      (line (X := (Y.at' (pr ∘ f) u).fm) (atp η (pr ∘ f) u)).sub (gr₀ f) := by
  refine Sec.ext (((Y.at' (pr ∘ f) u).fm.res_id _).trans ?_)
  exact congrArg ((Y.at' (pr ∘ f) u).fm.res (gr₀ (gr₀ f)))
    ((Y.at' (pr ∘ f) u).fm.res_id (eE η (pr ∘ f) u)).symm

theorem line_at {W : T.{u} K} {a b : Sec W.fm.toPre} {f : L → K} {W' : T.{u} L}
    {a' b' : Sec W'.fm.toPre} {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.sub ⟨_, p⟩ f = ⟨_, p'⟩) : Dv.sub ⟨W.sub pr, line (X := W.fm) p⟩ (up f) =
      ⟨W'.sub pr, line (X := W'.fm) p'⟩ := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := path_dv_inj (W := W.sub f) (a := a.sub f) (b := b.sub f)
    (p := p.sub f) h
  subst h₀; cases h₁; cases h₂; cases h₃; rfl

theorem line_dv_inj {W W' : T.{u} K} {a b : Sec W.fm.toPre} {a' b' : Sec W'.fm.toPre}
    {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.mk (W.sub pr) (line (X := W.fm) p) = ⟨W'.sub pr, line (X := W'.fm) p'⟩) :
    Dv.mk _ p = ⟨_, p'⟩ := by
  obtain rfl : W = W' := congrArg (fun v => (Dv.sub v (side false id)).ty) h
  have k := Dv.inj h
  obtain rfl : a = a' := (line_left (X := W.fm) p).symm.trans
    ((congrArg (fun s => Sec.sub s (side false id)) k).trans (line_left (X := W.fm) p'))
  obtain rfl : b = b' := (line_right (X := W.fm) p).symm.trans
    ((congrArg (fun s => Sec.sub s (side true id)) k).trans (line_right (X := W.fm) p'))
  rw [path_ext k]

/-- The values of a path between functions, as lines. -/
theorem atp_line_up (η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre) (z : L → K) (u : X.el z) :
    Dv.mk _ (atp (Y := Y.sub pr) (line (X := (X.pi Y).fm) (sext η)) (up z) (X.fm.res pr u)) =
      ⟨(Y.at' z u).sub pr, line (X := (Y.at' z u).fm) (atp η z u)⟩ := by
  refine (congrArg (Dv.mk _) (atp_line_sext η (up z) (X.fm.res pr u))).trans ?_
  exact (congrArg (fun v => Dv.sub v (gr₀ (up z))) (line_at (atp_sub η z u pr))).symm

/-- An extensionality path determines its values. -/
theorem sext_inj {η κ : Sec (X.pi (pathFam Y φ ψ)).fm.toPre} (h : sext η = sext κ) : η = κ := by
  refine pi_ext fun z u => ?_
  refine path_ext (W := Y.at' z u) (Dv.inj (X := (Y.at' z u).sub pr) ?_)
  exact (atp_line_up η z u).symm.trans (by rw [h]; exact atp_line_up κ z u)

/-- **Every path between functions is an extensionality path.** -/
theorem exists_sext (p : Sec ((X.pi Y).path φ ψ).fm.toPre) : ∃ η, p = sext η := by
  let q : Sec ((X.sub pr).pi (Y.sub pr)).fm.toPre := line (X := (X.pi Y).fm) p
  have hl : q.sub (side false id) = φ := line_left (X := (X.pi Y).fm) p
  have hr : q.sub (side true id) = ψ := line_right (X := (X.pi Y).fm) p
  have k : ∀ {L : St} (z : L → K) (u : X.el z), ∃ c : Sec ((pathFam Y φ ψ).at' z u).fm.toPre,
      Dv.mk _ (atp q (up z) (X.fm.res pr u)) =
        ⟨(Y.at' z u).sub pr, line (X := (Y.at' z u).fm) c⟩ := by
    intro L z u
    obtain ⟨l, h⟩ := Dv.of_ty (x := ⟨_, atp q (up z) (X.fm.res pr u)⟩) (Y.nat pr z u)
    have e : ∀ e, l.sub (side e id) = atp (q.sub (side e id)) z u := fun e => by
      refine Dv.inj (X := Y.at' z u) ((congrArg (fun v => Dv.sub v (side e id)) h).symm.trans ?_)
      refine (atp_sub q (up z) (X.fm.res pr u) (side e id)).trans ?_
      have a : (X.sub pr).fm.res (x := up z) (side e id) (X.fm.res pr u) = u :=
        (X.fm.res_res _ _ _).trans (X.fm.res_id u)
      exact congrArg (fun v => Dv.mk _ (atp q (up z ∘ side e id) v)) a
    exact ⟨ofLine (X := (Y.at' z u).fm) l ((e false).trans (by rw [hl]; rfl))
      ((e true).trans (by rw [hr]; rfl)), h.trans (congrArg (Dv.mk _) (line_ofLine _ _ _).symm)⟩
  choose c hc using @k
  obtain ⟨η, hη⟩ := exists_fn (Y := pathFam Y φ ψ) c fun {L M} z u g => by
    refine line_dv_inj (W := (Y.at' z u).sub g) (W' := Y.at' (z ∘ g) (X.fm.res g u))
      (a := (atp φ z u).sub g) (b := (atp ψ z u).sub g) (p := (c z u).sub g)
      (a' := atp φ (z ∘ g) (X.fm.res g u)) (b' := atp ψ (z ∘ g) (X.fm.res g u))
      (p' := c (z ∘ g) (X.fm.res g u)) ?_
    refine (congrArg (fun v => Dv.sub v (up g)) (hc z u)).symm.trans (Eq.trans ?_ (hc _ _))
    refine (atp_sub q (up z) (X.fm.res pr u) (up g)).trans ?_
    have a : (X.sub pr).fm.res (x := up z) (up g) (X.fm.res pr u) =
        X.fm.res pr (X.fm.res g u) := (X.fm.res_res _ _ _).trans (X.fm.res_res g pr u).symm
    exact congrArg (fun v => Dv.mk _ (atp q (up (z ∘ g)) v)) a
  refine ⟨η, path_ext (W := X.pi Y) (pi_ext (X := X.sub pr) (Y := Y.sub pr) fun f u => ?_)⟩
  refine Eq.trans ?_ (atp_line_sext η f u).symm
  rw [hη]
  refine Dv.inj (X := Y.at' (pr ∘ f) u) (Eq.trans ?_
    (congrArg (fun v => Dv.sub v (gr₀ f)) (hc (pr ∘ f) u)))
  refine Eq.trans ?_ (atp_sub q (up (pr ∘ f)) (X.fm.res pr u) (gr₀ f)).symm
  have a : (X.sub pr).fm.res (x := up (pr ∘ f)) (gr₀ f) (X.fm.res pr u) = u :=
    (X.fm.res_res _ _ _).trans (X.fm.res_id u)
  exact (congrArg (fun v => Dv.mk _ (atp q f v)) a).symm

theorem exists_isUn (t : Twists (pathFam Y φ ψ)) (η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre) :
    ∃ (η' : Sec (X.pi (pathFam Y φ ψ)).fm.toPre)
      (H : Sec (X.pi (pathFam (pathFam Y φ ψ) η' η)).fm.toPre), IsUn t H ∧
        ∀ {L : St} (f : L → K) (u : X.el f), atp η' f u = mv (W := Y.at' f u) (atp η f u) := by
  obtain ⟨η', h⟩ := exists_fn (Y := pathFam Y φ ψ)
    (fun f u => mv (W := Y.at' f u) (atp η f u)) fun f u g => mv_at (atp_sub η f u g)
  obtain ⟨H, k⟩ := exists_fn (Y := pathFam (pathFam Y φ ψ) η' η)
    (fun f u => recast (W := (pathFam Y φ ψ).at' f u) (h f u).symm rfl
      (unT (W := Y.at' f u) (t.at' f u) (atp η f u))) fun f u g => by
    refine Eq.trans (congrArg (fun v => Dv.sub v g) (recast_dv _ _ _)) ?_
    exact (unT_at (t.nat f u g) (atp_sub η f u g)).trans (recast_dv _ _ _).symm
  exact ⟨η', H, fun f u => (congrArg (Dv.mk _) (k f u)).trans (recast_dv _ _ _), h⟩

theorem IsUn.sub {t : Twists (pathFam Y φ ψ)} {η' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    {H : Sec (X.pi (pathFam (pathFam Y φ ψ) η' η)).fm.toPre} (h : IsUn t H) (f : L → K) :
    IsUn (X := X.sub f) (Y := Y.sub f) (φ := φ.sub f) (ψ := ψ.sub f) (t.sub f) (η' := η'.sub f)
      (η := η.sub f) (H.sub f) := fun g u => h (f ∘ g) u

/-- A path between extensionality paths. -/
noncomputable def sext₂ {η' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    (H : Sec (X.pi (pathFam (pathFam Y φ ψ) η' η)).fm.toPre) :
    Sec (((X.pi Y).path φ ψ).path (sext η') (sext η)).fm.toPre :=
  let l := line (X := (X.pi (pathFam Y φ ψ)).fm) (sext H)
  ofLine (X := ((X.pi Y).path φ ψ).fm)
    (sext (X := X.sub pr) (Y := Y.sub pr) (φ := φ.sub pr) (ψ := ψ.sub pr) l)
    (congrArg sext (line_left (X := (X.pi (pathFam Y φ ψ)).fm) (sext H)))
    (congrArg sext (line_right (X := (X.pi (pathFam Y φ ψ)).fm) (sext H)))

theorem sext₂_sub {η' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    (H : Sec (X.pi (pathFam (pathFam Y φ ψ) η' η)).fm.toPre) (f : L → K) :
    Dv.sub ⟨_, sext₂ H⟩ f = ⟨_, sext₂ (X := X.sub f) (Y := Y.sub f) (φ := φ.sub f)
      (ψ := ψ.sub f) (η' := η'.sub f) (η := η.sub f) (H.sub f)⟩ := rfl
theorem IsUn.uniq {t : Twists (pathFam Y φ ψ)} {η' κ' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    {H : Sec (X.pi (pathFam (pathFam Y φ ψ) η' η)).fm.toPre}
    {J : Sec (X.pi (pathFam (pathFam Y φ ψ) κ' η)).fm.toPre} (h : IsUn t H) (k : IsUn t J) :
    Dv.mk _ (sext₂ H) = ⟨_, sext₂ J⟩ := by
  have e : η' = κ' := pi_ext fun f u => by
    obtain ⟨-, h₁, -⟩ := T.path_inj (congrArg Dv.ty ((h f u).trans (k f u).symm))
    exact eq_of_heq h₁
  subst e
  rw [pi_ext fun f u => Dv.inj ((h f u).trans (k f u).symm)]

end

theorem Tw.act_heq {B : Fm.{u} K} (t : Tw B) {a b a' b' : Sec B.toPre} (h : a = a') (h' : b = b') :
    HEq (t.act a b) (t.act a' b') := by subst h; subst h'; rfl

/-- The twist of the paths of a type at the values of two functions to it. -/
@[reducible] def Tw.twists {X Z : T.{u} K} (t : Tw Z.fm)
    (φ ψ : Sec (X.pi (X.const Z)).fm.toPre) : Twists (pathFam (X.const Z) φ ψ) where
  at' := fun f u => (t.sub f).act (atp φ f u) (atp ψ f u)
  nat := fun f u g => by
    refine Tw.act_heq (t.sub (f ∘ g)) (a := (atp φ f u).sub g) (b := (atp ψ f u).sub g) ?_ ?_
    · exact Dv.inj (X := Z.sub (f ∘ g)) (atp_sub φ f u g)
    · exact Dv.inj (X := Z.sub (f ∘ g)) (atp_sub ψ f u g)

end ComputationalPaths.DependentPath.Corner
