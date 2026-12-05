import Mathlib

/-!
# Sign of the critical polynomial for the shifted Tricomi equation with scale-invariant mass

Source: https://arxiv.org/abs/2605.21769, Corollary 4, algebraic part (Diego Marcon, Wanderley
Nunes do Nascimento and Matheus C. Santos, "Blow-up for a Semilinear Tricomi-type Equation with
Scale-Invariant Mass in the Oscillatory Regime")

The paper studies `u_tt - (1+t)^(2l) Δu + μ²/(1+t)² u = |u|^p` on `ℝⁿ` with `n ≥ 1`, `-1 < l < 0`,
`μ² > 1/4`, `p > 1`, and proves that there is no global weak solution when the polynomial
`γ₀(n,l;p) = (n - 1 + l/(1+l)) p² - (n + 1 - 3l/(1+l)) p - 2` is negative. Corollary 4 then
describes the exponents `p` with `γ₀ < 0`.

Only that polynomial sign analysis is formalized here. The PDE nonexistence conclusion (the
blow-up statement, the notion of weak solution, the lifespan estimate) is NOT formalized.

Statement: for `n ≥ 1` and `-1 < l < 0`, we have `γ₀(n,l;1) = -4/(1+l)` (the paper's proof prints
`-6` there, which disagrees with its own formula; the sign is the same), and
* if `l ≤ -1 + 1/n`, then `γ₀ < 0` for all `p > 1`;
* if `l > -1 + 1/n`, there is a unique positive root `p_Str`, it exceeds `1`, and `γ₀ < 0` on
  `(1, p_Str)`.
-/

namespace OMA.S_arxiv_2605_21769

/-- The polynomial `γ₀(n,l;p) = (n - 1 + l/(1+l)) p² - (n + 1 - 3l/(1+l)) p - 2`. -/
noncomputable def gamma0 (n : ℕ) (l p : ℝ) : ℝ :=
  ((n : ℝ) - 1 + l / (1 + l)) * p ^ 2 - ((n : ℝ) + 1 - 3 * l / (1 + l)) * p - 2

/-- Corollary 4, algebraic part: sign of `γ₀` on the exponent range `p > 1`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ l : ℝ, -1 < l → l < 0 →
    gamma0 n l 1 = -4 / (1 + l) ∧
    (l ≤ -1 + 1 / (n : ℝ) → ∀ p : ℝ, 1 < p → gamma0 n l p < 0) ∧
    (-1 + 1 / (n : ℝ) < l →
      ∃ q : ℝ, (0 < q ∧ gamma0 n l q = 0 ∧ ∀ r : ℝ, 0 < r → gamma0 n l r = 0 → r = q) ∧
        1 < q ∧ ∀ p : ℝ, 1 < p → p < q → gamma0 n l p < 0) := by
  sorry

end OMA.S_arxiv_2605_21769
