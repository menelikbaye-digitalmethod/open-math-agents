import Mathlib

/-!
# Parametric transversality to a foliation
https://mathoverflow.net/questions/215026

The answer treats the foliation as a foliation of the target. A regular
smooth foliation is represented by its leaf tangent spaces, locally the
kernels of a smooth submersion of fixed codimension. Almost everywhere
means that the exceptional set has measure zero in each parameter chart.
-/

open MeasureTheory Set
open scoped ContDiff Manifold

namespace OMA.S_mo_215026

theorem main :
    ∀ (EM ES EN B : Type)
      [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
      [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
      [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [MeasureSpace ES] [BorelSpace ES] [Measure.IsAddHaarMeasure (volume : Measure ES)]
      (M S N : Type) [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace N]
      [T2Space M] [T2Space S] [T2Space N]
      [SecondCountableTopology M] [SecondCountableTopology S] [SecondCountableTopology N]
      [ChartedSpace EM M] [ChartedSpace ES S] [ChartedSpace EN N]
      [IsManifold 𝓘(ℝ, EM) ∞ M] [IsManifold 𝓘(ℝ, ES) ∞ S] [IsManifold 𝓘(ℝ, EN) ∞ N]
      [ConnectedSpace S]
      (D : N → Submodule ℝ EN) (F : M × S → N),
      (∀ y : N, ∃ (U : Set N) (p : N → B), IsOpen U ∧ y ∈ U ∧
        ContMDiffOn 𝓘(ℝ, EN) 𝓘(ℝ, B) ∞ p U ∧
        ∀ z ∈ U, Function.Surjective (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, B) p z) ∧
          LinearMap.ker (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, B) p z).toLinearMap = D z) →
      ContMDiff (𝓘(ℝ, EM).prod 𝓘(ℝ, ES)) 𝓘(ℝ, EN) ∞ F →
      (∀ x : M × S, LinearMap.range
        (mfderiv (𝓘(ℝ, EM).prod 𝓘(ℝ, ES)) 𝓘(ℝ, EN) F x).toLinearMap ⊔ D (F x) = ⊤) →
      ∀ u : S, volume ((chartAt ES u) '' ((chartAt ES u).source ∩
        {s | ¬ ∀ m : M, LinearMap.range
          (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EN) (fun x : M => F (x, s)) m).toLinearMap ⊔
            D (F (m, s)) = ⊤})) = 0 := by
  sorry

end OMA.S_mo_215026
