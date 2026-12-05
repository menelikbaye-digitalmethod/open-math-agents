import Mathlib

/-!
# Growth and concavity of the Schrödinger–Newton asymptotic prefactor

Michael K.-H. Kiessling, *On the asymptotic decay of the Schrödinger–Newton ground state*,
consequence of Proposition I.1 stated immediately after (3).
https://arxiv.org/abs/2101.01296

The input M is the squared L² norm in the bounds (3), and A is the positive
asymptotic coefficient. The monomial multiplying the exponential is strictly
increasing and strictly concave at positive radii. Its unbounded growth is
the obstruction to the purely exponential asymptotic discussed there.
-/

namespace OMA.S_arxiv_2101_01296

open Filter

noncomputable def prefactor (M A r : ℝ) : ℝ := A * r ^ (M / (8 * Real.pi) - 1)

theorem main : ∀ (M A : ℝ), 0 < A →
    (2 : ℝ) ^ (1 / 3 : ℝ) * 3 * Real.pi^2 ≤ M →
    M ≤ 8 * Real.pi ^ (3 / 2 : ℝ) →
    StrictMonoOn (prefactor M A) (Set.Ioi 0) ∧
    StrictConcaveOn ℝ (Set.Ioi 0) (prefactor M A) ∧
    Tendsto (prefactor M A) atTop atTop := by
  sorry

end OMA.S_arxiv_2101_01296
