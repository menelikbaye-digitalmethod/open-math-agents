import Mathlib

/-!
# Hellinger convergence for Gaussian surrogate posteriors

Sudeb Majee, Anuj Abhishek, Thilo Strauss and Taufiquar Khan,
*MCMC-Net: Accelerating Markov Chain Monte Carlo with Neural Networks for Inverse Problems*,
Theorem 3 in version 2.
https://arxiv.org/abs/2412.16883

For fixed data and standard Gaussian noise, the posterior density relative
to the prior is the Gaussian likelihood divided by its prior integral.
The forward-model approximation from Theorem 2 enters through its error bound
in the prior L² norm. The Frobenius norm for matrix observations is the
Euclidean norm after indexing observations by their entries.
-/

namespace OMA.S_arxiv_2412_16883

open MeasureTheory Filter
open scoped Topology

noncomputable def likelihood {X : Type} {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (G : X → EuclideanSpace ℝ (Fin d)) (w : X) : ℝ :=
  Real.exp (-(‖y - G w‖ ^ 2) / 2)

noncomputable def evidence {X : Type} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (y : EuclideanSpace ℝ (Fin d)) (G : X → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w, likelihood y G w ∂μ

noncomputable def hellinger {X : Type} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (y : EuclideanSpace ℝ (Fin d))
    (G H : X → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ((∫ w, (Real.sqrt (likelihood y G w / evidence μ y G) -
                    Real.sqrt (likelihood y H w / evidence μ y H)) ^ 2 ∂μ) / 2)

theorem main : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (G : X → EuclideanSpace ℝ (Fin d)) (Gε : ℝ → X → EuclideanSpace ℝ (Fin d)),
    Measurable G → (∀ ε, Measurable (Gε ε)) →
    (∀ ε > 0, eLpNorm (Gε ε - G) 2 μ ≤ ENNReal.ofReal ε) →
    Tendsto (fun ε => hellinger μ y G (Gε ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

end OMA.S_arxiv_2412_16883
