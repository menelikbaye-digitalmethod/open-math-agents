import Mathlib

open MeasureTheory

namespace OMA.S_mo_309863

/-- Title: Question about the paper of Soundararajan and Radziwill on Selberg's CLT for log|ζ(1/2+it)|.
Source: https://mathoverflow.net/questions/309863

Moment extraction from Lemma 1, with its error bounds left as parameters.
Here `f` can be `t ↦ 𝒫₀(σ₀ + it)`, `L` the variance parameter of the
complex polynomial (asymptotically `log log T`), and `E` and `D` the
absolute off-diagonal and diagonal error bounds, respectively. The
integrals are on `[T, 2T]`, with the endpoints immaterial. -/
theorem main :
    ∀ (T L E D : ℝ) (f : ℝ → ℂ) (k : ℕ),
      let μ := volume.restrict (Set.Ioc T (2 * T))
      let M := fun j : ℕ => ∫ t, f t ^ j * (starRingEnd ℂ (f t)) ^ (k - j) ∂μ
      let R := ∫ t, (f t).re ^ k ∂μ
      let w := fun j : ℕ => (k.choose j : ℝ) / 2 ^ k
      0 ≤ E → 0 ≤ D →
      (∀ j ∈ Finset.range (k + 1),
        Integrable (fun t => f t ^ j * (starRingEnd ℂ (f t)) ^ (k - j)) μ) →
      (∀ j ∈ Finset.range (k + 1), j ≠ k - j → ‖M j‖ ≤ E) →
      (R : ℂ) = ∑ j ∈ Finset.range (k + 1), (w j : ℂ) * M j ∧
      (Odd k → |R| ≤ E) ∧
      (∀ m : ℕ, k = 2 * m →
        ‖M m - ((T * (m.factorial : ℝ) * L ^ m : ℝ) : ℂ)‖ ≤ D →
        |R - w m * (T * (m.factorial : ℝ) * L ^ m)| ≤ E + w m * D) := by
  sorry

end OMA.S_mo_309863
