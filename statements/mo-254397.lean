import Mathlib

/-!
# Cycles and homology classes on quotient manifolds

Source: https://mathoverflow.net/questions/254397
Credit: @harryxo

Suppose a finite group acts freely on a manifold. Can two cycles representing the same
integer homology class on the manifold project to different classes in the quotient?

Formalization notes:
* The manifold is a Hausdorff, second-countable space charted over a finite-dimensional
  real Euclidean space. The finite group acts continuously, and freeness is expressed
  by `IsCancelSMul`.
* The orbit space has the quotient topology. As in the source discussion, a cycle is
  pushed forward as a singular chain with integer coefficients. Postcomposition of
  its simplices with the projection retains all multiplicities.
* `main` says that homologous cycles have homologous pushforwards in every degree. A disproof would exhibit two homologous cycles with nonhomologous
  pushforwards.
-/

namespace OMA.S_mo_254397

open AlgebraicTopology CategoryTheory

universe u v

/-- Singular chains with integer coefficients. -/
noncomputable abbrev integerChains := (singularChainComplexFunctor.{u} (ModuleCat.{u} ℤ)).obj
  (ModuleCat.of ℤ (ULift.{u} ℤ))

/-- The canonical continuous projection onto the orbit space. -/
def orbitProjection (G : Type v) (M : Type u) [Group G] [MulAction G M] [TopologicalSpace M] :
    TopCat.of M ⟶ TopCat.of (Quotient (MulAction.orbitRel G M)) :=
  TopCat.ofHom ⟨@Quotient.mk' M (MulAction.orbitRel G M),
    continuous_quotient_mk' (s := MulAction.orbitRel G M)⟩

theorem main : ∀ (d : ℕ) (G : Type v) (M : Type u) [Group G] [Finite G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [MulAction G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
    (n : ℕ) (c₁ c₂ : ((integerChains.obj (TopCat.of M)).cycles n : Type u)),
    (integerChains.obj (TopCat.of M)).homologyπ n c₁ =
      (integerChains.obj (TopCat.of M)).homologyπ n c₂ →
    let q := integerChains.map (orbitProjection G M)
    let target := integerChains.obj (TopCat.of (Quotient (MulAction.orbitRel G M)))
    target.homologyπ n (HomologicalComplex.cyclesMap q n c₁) =
      target.homologyπ n (HomologicalComplex.cyclesMap q n c₂) := by
  sorry

end OMA.S_mo_254397
