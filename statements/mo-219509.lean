import Mathlib

open Filter Topology

namespace OMA.S_mo_219509

private def partialDenominator (q : ℂ) (j : ℕ) : ℂ :=
  1 + q ^ (4 * j + 2)

private def partialNumerator (q : ℂ) (j : ℕ) : ℂ :=
  let s : ℂ := (-1) ^ j
  s * q ^ (2 * j) * (1 - s * q ^ (2 * j - 1)) * (1 - s * q ^ (2 * j + 1))

/-- Numerator and denominator of the finite tail beginning at index `j`. -/
private def tailFraction (q : ℂ) : ℕ → ℕ → ℂ × ℂ
  | 0, j => (partialDenominator q j, 1)
  | n + 1, j =>
      let tail := tailFraction q n (j + 1)
      (partialDenominator q j * tail.1 + partialNumerator q (j + 1) * tail.2, tail.1)

private noncomputable def pochhammerRatio (q : ℂ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (1 + q ^ (2 * i + 1)) / (1 - q ^ (2 * i + 2))

private noncomputable def seriesRatio (q : ℂ) : ℂ :=
  (∑' n : ℕ, q ^ (n * (n + 1)) * pochhammerRatio q n) /
    (∑' n : ℕ, q ^ (n ^ 2) * pochhammerRatio q n)

/-- MathOverflow 219509. `w` is the common choice of `q^(1/2)` in the
continued fraction and the ratio of Göllnitz–Gordon series. -/
theorem main :
    ∀ q w : ℂ, q ≠ 0 → ‖q‖ < 1 → w ^ 2 = q →
      (∀ᶠ n : ℕ in atTop, (tailFraction q n 0).1 ≠ 0) ∧
      Tendsto (fun n : ℕ => w * (1 - q) * (tailFraction q n 0).2 / (tailFraction q n 0).1)
        atTop (𝓝 (w * seriesRatio q)) := by
  sorry

end OMA.S_mo_219509
