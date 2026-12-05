import Mathlib

/-!
# The explicit diffusivity profile solves its ODE

Giuseppe Cannizzaro, Quentin Moulard, and Fabio Toninelli,
*Superdiffusive Central Limit Theorem for the Stochastic Burgers Equation
at the critical dimension*, Section 3.3, equations (3.17) and (3.19).
https://arxiv.org/abs/2501.00344

The explicit scale-dependent diffusivity profile starts at zero and
its derivative is the reciprocal square root of the profile plus ντ.
The normalization of ντ is the one in equation (1.16).
-/

namespace OMA.S_arxiv_2501_00344

noncomputable def nu (τ : ℝ) : ℝ := 1 / (max 1 (Real.log τ)) ^ (2 / 3 : ℝ)

noncomputable def profile (τ x : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * x + (nu τ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) - nu τ

theorem main : ∀ τ : ℝ, 0 < τ →
    profile τ 0 = 0 ∧ ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (profile τ) (1 / Real.sqrt (nu τ + profile τ x)) x := by
  sorry

end OMA.S_arxiv_2501_00344
