import Mathlib

/-!
# The proposed asymptotic for a terminating hypergeometric series

MathOverflow question by gondolier, https://mathoverflow.net/questions/35648.
The conjecture is that the ratio of the terminating Gauss series
₂F₁(-m, m; 1/2 - m; β) to |4β|^m tends to one. The domain for β is
the image of β = α² / (2α² - 1) for positive α with α² ≠ 1/2.
-/

namespace OMA.S_mo_35648

open Filter Finset

/-- The ratio of the coefficients of degrees m - i - 1 and m - i. -/
noncomputable def reverseRatio (m i : ℕ) : ℝ :=
  ((m : ℝ) - i) / (2 * m - 1 - i) * ((i : ℝ) + 1 / 2) / (i + 1)

/-- The terminating Gauss series ₂F₁(-m, m; 1/2 - m; β), summed
from highest degree to lowest. For positive m the leading coefficient is
(m)ₘ / (1/2)ₘ = 4^m / 2. The successive coefficient ratios follow
by cancelling adjacent Pochhammer terms. -/
noncomputable def gaussSeries (m : ℕ) (β : ℝ) : ℝ :=
  if m = 0 then 1 else
    ∑ j ∈ range (m + 1), (4 : ℝ) ^ m / 2 *
      (∏ i ∈ range j, reverseRatio m i) * β ^ (m - j)

theorem main : ∀ β : ℝ, β < 0 ∨ 1 / 2 < β →
    Asymptotics.IsEquivalent atTop
      (fun m : ℕ ↦ gaussSeries m β) (fun m : ℕ ↦ |4 * β| ^ m) := by
  sorry

end OMA.S_mo_35648
