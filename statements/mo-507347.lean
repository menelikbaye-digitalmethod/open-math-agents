import Mathlib

/-!
# Positivity of the continuation of a Hermite-moment series (MathOverflow 507347)

Source: https://mathoverflow.net/questions/507347
Credit: Sudharsan Rajendiran

Let `γ` be the standard Gaussian measure on `ℝ`, `H_n` the orthonormal probabilists' Hermite
polynomials (`H_n = He_n / √(n!)`), fix an integer `k ≥ 3`, let `G ∼ N(0,1)`, `Y = H_(2k)(G)`,
`c_n = E[Y^(n+2)] / (n+1)` and
`F_k(t) = 1 + 2k ∑_(n ≥ 0) (-1)^n c_n t^(n+2) / (kn+2k)!`, a power series with finite positive
radius of convergence. The asker proves `F_k ≥ 0` on the interval of convergence `[0, R)` and
believes that the analytic continuation of `F_k` over the whole positive real axis `[0, ∞)` is
nonnegative. This belief is the statement below.

Formalization: the analytic continuation is a function `F : ℝ → ℝ` that is real-analytic at
every point of `[0, ∞)` and agrees with the series at every `t ≥ 0` where the series converges;
the claim asserts that such an `F` exists and is nonnegative on `[0, ∞)`. (On the connected set
`[0, ∞)` such a continuation is unique.) `Polynomial.hermite` is Mathlib's probabilists'
Hermite polynomial `He_n`.
-/

namespace OMA.S_mo_507347

open MeasureTheory ProbabilityTheory

/-- Orthonormal probabilists' Hermite polynomial `H_m(x) = He_m(x) / √(m!)`. -/
noncomputable def H (m : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.hermite m) / Real.sqrt (m.factorial : ℝ)

/-- `c_n = E[H_(2k)(G)^(n+2)] / (n+1)` with `G` standard Gaussian. -/
noncomputable def c (k n : ℕ) : ℝ :=
  (1 / ((n : ℝ) + 1)) * ∫ x, (H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1)

/-- The `n`-th term `(-1)^n c_n t^(n+2) / (kn+2k)!` of the series. -/
noncomputable def term (k n : ℕ) (t : ℝ) : ℝ :=
  (-1) ^ n * c k n * t ^ (n + 2) / ((k * n + 2 * k).factorial : ℝ)

theorem main :
    ∀ k : ℕ, 3 ≤ k →
      ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → Summable (fun n => term k n t) →
          F t = 1 + 2 * (k : ℝ) * ∑' n, term k n t) ∧
        ∀ t : ℝ, 0 ≤ t → 0 ≤ F t := by
  sorry

end OMA.S_mo_507347
