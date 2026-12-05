import Mathlib

/-!
# Spray identities for the general Landsberg class

S. G. Elgendi, *Solutions for the Landsberg unicorn problem in Finsler geometry*,
the formulas for Θ and the derivative quotient in the proof of Theorem 4.11.
https://arxiv.org/abs/1908.10910

The scalar slope variable s ranges over the interior of (-1, 1). For the general
class, substituting its explicit Q into the spray formulas yields the two
closed forms below, on the domain where their denominators are nonzero.
-/

namespace OMA.S_arxiv_1908_10910

noncomputable def sprayQ (p q s : ℝ) : ℝ := p * Real.sqrt (1 - s ^ 2) + q * s

noncomputable def sprayTheta (p q s : ℝ) : ℝ :=
  (sprayQ p q s - s * deriv (sprayQ p q) s) /
    (2 * (1 + s * sprayQ p q s + (1 - s ^ 2) * deriv (sprayQ p q) s))

theorem main : ∀ (p q s : ℝ), p ≠ 0 → 1 + q ≠ 0 → -1 < s → s < 1 →
    sprayTheta p q s = p / (2 * (1 + q) * Real.sqrt (1 - s ^ 2)) ∧
      deriv (sprayQ p q) s / (sprayQ p q s - s * deriv (sprayQ p q) s) =
        -s + q * Real.sqrt (1 - s ^ 2) / p := by
  sorry

end OMA.S_arxiv_1908_10910
