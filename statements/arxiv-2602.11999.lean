import Mathlib

/-!
# Linear monotonicity of pairwise zero-sum games

Guillaume Wang and Lénaïc Chizat, *Local convergence of mean-field
Langevin dynamics: from gradient flows to linearly monotone games*,
Section 5.1, the pairwise zero-sum polymatrix game calculation for (5.3).
https://arxiv.org/abs/2602.11999

Each player has two probability strategies and its own strategy space.
The interaction of the two strategy differences is the alternating sum
of the four product-measure integrals. Under antisymmetry of the kernels,
the linear monotonicity pairing vanishes, including for continuous strategies.
-/

namespace OMA.S_arxiv_2602_11999

open MeasureTheory

noncomputable def differencePairing {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ μ' : Measure X) (ν ν' : Measure Y) (k : X × Y → ℝ) : ℝ :=
  (∫ z, k z ∂μ.prod ν) - (∫ z, k z ∂μ.prod ν') -
    (∫ z, k z ∂μ'.prod ν) + (∫ z, k z ∂μ'.prod ν')

theorem main : ∀ (I : Type) [Fintype I] (X : I → Type) [∀ i, MeasurableSpace (X i)]
    (μ μ' : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (μ' i)] (k : ∀ i j, X i × X j → ℝ),
    (∀ i j z, k i j z = -k j i z.swap) →
    (∀ i j, Integrable (k i j) ((μ i).prod (μ j)) ∧
      Integrable (k i j) ((μ i).prod (μ' j)) ∧
      Integrable (k i j) ((μ' i).prod (μ j)) ∧
      Integrable (k i j) ((μ' i).prod (μ' j))) →
    (∑ i, ∑ j, differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j)) = 0 := by
  sorry

end OMA.S_arxiv_2602_11999
