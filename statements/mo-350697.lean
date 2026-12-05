import Mathlib

/-!
# Expanding sin(x / ε) / x in powers of ε

Source: https://mathoverflow.net/questions/350697 (Michael Engelhardt, 18 January 2020).

The question asks whether `sin(x / ε) / x` admits an asymptotic expansion in positive powers
of `ε` as `ε → 0⁺` in the sense of distributions, with leading term `π * δ(x)`.

We formalize the two complementary parts of the answer:
1. On Schwartz test functions `φ : SchwartzMap ℝ ℝ`, the pairing
   `∫ x, (Real.sin (x / ε) / x) * φ x` equals `π * φ 0 + O(ε ^ N)` for every `N : ℕ`
   as `ε → 0⁺`. Thus all positive-power distributional coefficients `ε ^ k` (`k ≥ 1`)
   vanish identically.
2. In contrast, on bounded intervals `[-R, R]` (`R > 0`, corresponding to `φ ≡ 1` on `[-R, R]`),
   the integral exhibits an explicit `O(ε)` boundary oscillation:
   `∫ x in -R..R, Real.sin (x / ε) / x = π - 2 * ε * Real.cos (R / ε) / R + O(ε ^ 2)`.
-/

namespace OMA.S_mo_350697

open MeasureTheory intervalIntegral

theorem main :
    (∀ (φ : SchwartzMap ℝ ℝ) (N : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε →
        |(∫ x : ℝ, (Real.sin (x / ε) / x) * φ x) - Real.pi * φ 0| ≤ C * ε ^ N) ∧
    (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
      |(∫ x in -R..R, Real.sin (x / ε) / x) - (Real.pi - 2 * ε * Real.cos (R / ε) / R)| ≤
        4 * ε ^ 2 / R ^ 2) := by
  sorry

end OMA.S_mo_350697
