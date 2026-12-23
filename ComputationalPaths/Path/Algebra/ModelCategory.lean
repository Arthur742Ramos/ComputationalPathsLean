/-
# ModelCategory

Model categories via computational paths.

This public module surfaces representative constructions from
`ModelCategoryDeep` under the `ComputationalPaths.Path.Algebra.ModelCategory`
namespace. Since the deep module is already imported by the path umbrella, this
wrapper improves discoverability without changing the underlying semantics.
-/

import ComputationalPaths.Path.Algebra.ModelCategoryDeep
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths.Path.Algebra.ModelCategory

universe u v

/-! ## Representative model-category paths -/

@[inline] noncomputable def trivFib_is_fib_path
    (mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u})
    {a b : mc.cat.Obj} (f : mc.cat.Hom a b) (h : mc.isTrivFib f) :=
  ComputationalPaths.Path.Algebra.ModelCategoryDeep.trivFib_is_fib_path mc f h

theorem trivFib_is_fib_path_length
    (mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u})
    {a b : mc.cat.Obj} (f : mc.cat.Hom a b) (h : mc.isTrivFib f) :
    _root_.ComputationalPaths.Path.length (trivFib_is_fib_path mc f h) = 1 := by
  simp [trivFib_is_fib_path,
    ComputationalPaths.Path.Algebra.ModelCategoryDeep.trivFib_is_fib_path]

@[inline] noncomputable def fib_weq_trivFib_path
    (mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u})
    {a b : mc.cat.Obj} (f : mc.cat.Hom a b) (hf : mc.isFib f) (hw : mc.isWeq f) :=
  ComputationalPaths.Path.Algebra.ModelCategoryDeep.fib_weq_trivFib_path mc f hf hw

theorem fib_weq_trivFib_path_length
    (mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u})
    {a b : mc.cat.Obj} (f : mc.cat.Hom a b) (hf : mc.isFib f) (hw : mc.isWeq f) :
    _root_.ComputationalPaths.Path.length (fib_weq_trivFib_path mc f hf hw) = 1 := by
  simp [fib_weq_trivFib_path,
    ComputationalPaths.Path.Algebra.ModelCategoryDeep.fib_weq_trivFib_path]

@[inline] noncomputable def cof_trivfib_sum_path
    {mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u}}
    (fact : ComputationalPaths.Path.Algebra.ModelCategoryDeep.CofTrivFibFact mc) :=
  ComputationalPaths.Path.Algebra.ModelCategoryDeep.cof_trivfib_sum_path fact

theorem cof_trivfib_sum_path_length
    {mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u}}
    (fact : ComputationalPaths.Path.Algebra.ModelCategoryDeep.CofTrivFibFact mc) :
    _root_.ComputationalPaths.Path.length (cof_trivfib_sum_path fact) = 1 := by
  simp [cof_trivfib_sum_path,
    ComputationalPaths.Path.Algebra.ModelCategoryDeep.cof_trivfib_sum_path]

@[inline] noncomputable def two_of_three_compose_path
    {mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u}}
    (tot : ComputationalPaths.Path.Algebra.ModelCategoryDeep.TwoOfThree mc) :=
  ComputationalPaths.Path.Algebra.ModelCategoryDeep.two_of_three_compose_path tot

theorem two_of_three_compose_path_length
    {mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u}}
    (tot : ComputationalPaths.Path.Algebra.ModelCategoryDeep.TwoOfThree mc) :
    _root_.ComputationalPaths.Path.length (two_of_three_compose_path tot) = 1 := by
  simp [two_of_three_compose_path,
    ComputationalPaths.Path.Algebra.ModelCategoryDeep.two_of_three_compose_path]

@[inline] noncomputable def trivFib_fib_weq_chain
    (mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u})
    {a b : mc.cat.Obj} (f : mc.cat.Hom a b) (h : mc.isTrivFib f) :=
  ComputationalPaths.Path.Algebra.ModelCategoryDeep.trivFib_fib_weq_chain mc f h

theorem trivFib_fib_weq_chain_length
    (mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u})
    {a b : mc.cat.Obj} (f : mc.cat.Hom a b) (h : mc.isTrivFib f) :
    _root_.ComputationalPaths.Path.length (trivFib_fib_weq_chain mc f h) = 2 := by
  simp [trivFib_fib_weq_chain,
    ComputationalPaths.Path.Algebra.ModelCategoryDeep.trivFib_fib_weq_chain,
    ComputationalPaths.Path.Algebra.ModelCategoryDeep.trivFib_is_fib_path,
    ComputationalPaths.Path.Algebra.ModelCategoryDeep.trivFib_is_weq_path]

@[inline] noncomputable def quillen_adj_sym_path
    {mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u}}
    {nc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{v}}
    (qp : ComputationalPaths.Path.Algebra.ModelCategoryDeep.QuillenPair mc nc)
    {a : mc.cat.Obj} {x : nc.cat.Obj} (f : nc.cat.Hom (qp.leftVal a) x) :=
  ComputationalPaths.Path.Algebra.ModelCategoryDeep.quillen_adj_sym_path qp f

theorem quillen_adj_sym_path_length
    {mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u}}
    {nc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{v}}
    (qp : ComputationalPaths.Path.Algebra.ModelCategoryDeep.QuillenPair mc nc)
    {a : mc.cat.Obj} {x : nc.cat.Obj} (f : nc.cat.Hom (qp.leftVal a) x) :
    _root_.ComputationalPaths.Path.length (quillen_adj_sym_path qp f) = 1 := by
  simp [quillen_adj_sym_path,
    ComputationalPaths.Path.Algebra.ModelCategoryDeep.quillen_adj_sym_path,
    ComputationalPaths.Path.Algebra.ModelCategoryDeep.quillen_adj_path]

@[inline] noncomputable def model_id_weq_path
    (mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u})
    (a : mc.cat.Obj) :=
  ComputationalPaths.Path.Algebra.ModelCategoryDeep.model_id_weq_path mc a

theorem model_id_weq_path_length
    (mc : ComputationalPaths.Path.Algebra.ModelCategoryDeep.ModelCat.{u})
    (a : mc.cat.Obj) :
    _root_.ComputationalPaths.Path.length (model_id_weq_path mc a) = 1 := by
  simp [model_id_weq_path,
    ComputationalPaths.Path.Algebra.ModelCategoryDeep.model_id_weq_path]

end ComputationalPaths.Path.Algebra.ModelCategory
