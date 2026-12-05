import Mathlib

namespace OMA.S_arxiv_2611_05154

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The normalized Bessel multiplier in the Fourier convention with frequency factor two pi. -/
def sphericalMultiplier (n : ℕ) (α r : ℝ) : ℝ :=
  let a := α + (n : ℝ) / 2
  Real.Gamma a * ∑' j : ℕ,
    (-((Real.pi * r) ^ 2)) ^ j / ((j.factorial : ℝ) * Real.Gamma (a + j))

def sphericalMean {n : ℕ} (α t : ℝ) (f : SchwartzMap (Space n) ℂ) : Space n → ℂ :=
  𝓕⁻ (fun ξ : Space n => (sphericalMultiplier n α (t * ‖ξ‖) : ℂ) *
    (𝓕 (f : Space n → ℂ)) ξ)

def sphericalMaximal {n : ℕ} (α : ℝ) (f : SchwartzMap (Space n) ℂ)
    (x : Space n) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, ENNReal.ofReal ‖sphericalMean α t.val f x‖

/-- Strong-type boundedness on the dense space of Schwartz test functions. -/
def StrongBounded (n : ℕ) (α p : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : SchwartzMap (Space n) ℂ,
    (∫⁻ x, (sphericalMaximal α f x) ^ p) ≤
      (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p

def criticalExponent (n : ℕ) : ℝ :=
  2 * (n : ℝ) / ((n : ℝ) - 1)

/-- The sharp-boundedness conjecture with its different endpoint conventions. -/
theorem main :
    ∀ (n : ℕ) (α p : ℝ), 2 ≤ n → 1 ≤ p →
      (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
      (StrongBounded n α p ↔
        1 < p ∧
          ((p < 2 ∧ 1 - (n : ℝ) + (n : ℝ) / p < α) ∨
           (2 ≤ p ∧ p ≤ criticalExponent n ∧ 1 / p - ((n : ℝ) - 1) / 2 < α) ∨
           (criticalExponent n < p ∧ -((n : ℝ) - 1) / p ≤ α))) := by
  sorry

end

end OMA.S_arxiv_2611_05154
