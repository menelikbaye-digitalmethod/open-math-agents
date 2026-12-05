import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin

/-!
# A simple decomposition for fractional Brownian motion with parameter $H<1/2$

Source: https://mathoverflow.net/questions/44528
Credit: @yhay81

The question splits the covariance of fractional Brownian motion with Hurst parameter
`H ∈ (0, 1)` as `C_X(s,t) = C_Y(s,t) + s^{2H}/2` for `0 ≤ s ≤ t`, where
`C_Y(s,t) = (t^{2H} - (t - s)^{2H}) / 2`. It then says that `C_Y` must be nonnegative definite to
be a covariance function and that, as numerical results indicate (and "can probably be easily
proved"), this is not the case for `H > 1/2`. That claim is stated here.

`C_Y` is extended symmetrically to all `s, t ≥ 0`, as a covariance function is, by
`C_Y(s,t) = (max(s,t)^{2H} - |t - s|^{2H}) / 2`, which agrees with the formula of the question
for `s ≤ t`. Nonnegative definite means: for all finitely many times `t_1, ..., t_n ≥ 0` and all
real coefficients `c_1, ..., c_n`, `∑_{i,j} c_i c_j C_Y(t_i, t_j) ≥ 0`. Powers are real powers.

Not stated here: the companion claim that `C_Y` is nonnegative definite for `H < 1/2`, and the
decomposition `X = Y + Z` itself.
-/

namespace OMA.S_mo_44528

/-- For `1/2 < H < 1`, the kernel `C_Y(s,t) = (max(s,t)^{2H} - |t - s|^{2H}) / 2` on `[0, ∞)` is
not nonnegative definite. -/
theorem main :
    ∀ H : ℝ, 1 / 2 < H → H < 1 →
      ¬ ∀ (n : ℕ) (t c : Fin n → ℝ), (∀ i, 0 ≤ t i) →
        0 ≤ ∑ i, ∑ j, c i * c j *
          ((max (t i) (t j) ^ (2 * H) - |t j - t i| ^ (2 * H)) / 2) := by
  sorry

end OMA.S_mo_44528
