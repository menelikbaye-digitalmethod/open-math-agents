import Mathlib

/-!
# A logarithmic maximum bound under a local exponential moment

Source: https://mathoverflow.net/questions/421569

A uniform two-sided exponential moment is enough for the expected squared
maximum of normalized weighted sums to grow at most logarithmically, provided
the largest coefficient is of order at most the reciprocal square root of the
logarithm of the number of sums. The random inputs are independent and
centered. Identical distribution and unit variance are unnecessary.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_421569

noncomputable section

abbrev sumFamily {Ω I J : Type*} [Fintype I] (X : I → Ω → ℝ) (a : J → I → ℝ)
    (j : J) (ω : Ω) : ℝ := ∑ i, a j i * X i ω

def maxAbs {J : Type*} [Fintype J] [Nonempty J] (z : J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => |z j|

def logCount (J : Type*) [Fintype J] : ℝ := Real.log (2 * Fintype.card J)

def momentConstant (R L : ℝ) : ℝ := 4 * L / R ^ 2

theorem main :
    ∀ (Ω I J : Type*) [MeasurableSpace Ω] [Fintype I] [Fintype J] [Nonempty J]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ) (a : J → I → ℝ)
      (R L : ℝ),
      iIndepFun X μ → (∀ i, Measurable (X i)) →
      (∀ i, Integrable (X i) μ ∧ ∫ ω, X i ω ∂μ = 0) →
      0 < R → 0 ≤ L →
      (∀ i, Integrable (fun ω => Real.exp (2 * R * |X i ω|)) μ ∧
        (∫ ω, Real.exp (2 * R * |X i ω|) ∂μ) ≤ L) →
      (∀ j, ∑ i, (a j i) ^ 2 = 1) →
      (∀ r : ℝ, 0 < r → (∀ j i, r * |a j i| ≤ R) →
        Integrable (fun ω => (maxAbs (fun j => sumFamily X a j ω)) ^ 2) μ ∧
        (∫ ω, (maxAbs (fun j => sumFamily X a j ω)) ^ 2 ∂μ) ≤
          2 * (logCount J / r + momentConstant R L * r) ^ 2 + 4 / r ^ 2) ∧
      ((∀ j i, Real.sqrt (logCount J) * |a j i| ≤ R) →
        (∫ ω, (maxAbs (fun j => sumFamily X a j ω)) ^ 2 ∂μ) ≤
          2 * (1 + momentConstant R L) ^ 2 * logCount J + 4 / logCount J) := by
  sorry

end
end OMA.S_mo_421569
