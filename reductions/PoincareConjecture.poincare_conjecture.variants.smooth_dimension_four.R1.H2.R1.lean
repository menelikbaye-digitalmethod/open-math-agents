import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1
import Mathlib

/-! A smooth map into the standard sphere with injective differential everywhere
would suffice. The analytic step uses the inverse function theorem in charts.
The topological step glues sections over the two stereographic charts. -/
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1
open Set Function
open scoped Manifold ContDiff Topology

/-- A smooth map between equal-dimensional manifolds with full-rank differential
is locally invertible in the smooth category. -/
def H1 : Prop :=
  ∀ (k : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ M] [IsManifold (𝓡 k) ∞ N] (f : M → N),
    ContMDiff (𝓡 k) (𝓡 k) ∞ f →
    (∀ x, Injective (mfderiv (𝓡 k) (𝓡 k) f x)) →
    IsLocalDiffeomorph (𝓡 k) (𝓡 k) ∞ f

/-- A local homeomorphism from a compact connected Hausdorff space to a
sphere of dimension at least two consists of a single sheet. -/
def H2 : Prop :=
  ∀ (n : ℕ) (E : Type) [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
    [CompactSpace E] (p : E → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+3))) 1),
    IsLocalHomeomorph p → Bijective p

/-- The geometric existence problem for the given smooth atlas. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [SecondCountableTopology M],
    (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    ∃ f : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1, ContMDiff (𝓡 4) (𝓡 4) ∞ f ∧
      ∀ x, Injective (mfderiv (𝓡 4) (𝓡 4) f x)

theorem geometric_of_smoothing (smoothing : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1.H2) : H3 := by
  intro M _ _ _ _ _ _ h
  obtain ⟨g⟩ := smoothing M h
  exact ⟨g,g.contMDiff_toFun,fun x => (g.mfderivToContinuousLinearEquiv (by simp) x).injective⟩

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1.H2 := by
  intro analytic topological geometric M _ _ _ _ _ _ h
  have dim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 5)) :=
    Module.one_lt_rank_of_one_lt_finrank (by norm_num)
  letI : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere dim 0 (by norm_num : (0:ℝ) ≤ 1))
  letI : ConnectedSpace M := h.connectedSpace_iff.mpr inferInstance
  obtain ⟨f,sm,rank⟩ := geometric M h
  have loc := analytic 4 M _ f sm rank
  exact ⟨loc.diffeomorphOfBijective (topological 2 M f loc.isLocalHomeomorph)⟩
end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1
