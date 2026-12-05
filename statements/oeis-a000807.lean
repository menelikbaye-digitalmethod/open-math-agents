import Mathlib

/-!
# OEIS A000807: a modified Bessel series for the quadratic invariants

Source: https://oeis.org/A000807
"Quadratic invariants", offset 0, terms 1, 2, 14, 182, 3614, 99302, 3554894, ... The entry gives
(Vladeta Jovovic, Sep 08 2002) the e.g.f. `exp(exp(x) + exp(-x) - 2)`, equivalently
`a(n) = ∑_{k=0}^{2n} (-1)^k binomial(2n, k) Bell(k) Bell(2n - k)`.
Conjecture (Velin Yanev, Aug 29 2026): `a(n) = 2*exp(-2) * Sum_{k >= 1} k^(2*n)*BesselI(k, 2)` for
`n > 0`.

Conventions. The title does not define the sequence, so `a n` is taken from the e.g.f. The
function `exp(exp x + exp(-x) - 2)` is even, and the terms are its coefficients at `x^(2n)/(2n)!`
(both formulas above give `a(1) = 2`, `a(2) = 14`); since the function is entire, `a n` is its
`2n`-th derivative at `0`, as a real number. This reproduces `a(0), ..., a(10)` (exact series
computation). `BesselI(k, x)` is the modified Bessel function of the first kind, which Mathlib does
not have; for integer `k ≥ 0` it is given by its series
`I_k(x) = ∑_{m ≥ 0} (x/2)^(2m+k) / (m! (m+k)!)`. The sum over `k ≥ 1` is written with `k + 1` for
`k : ℕ` and stated with `HasSum`, so the conjecture includes its convergence.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a000807

/-- A000807: the `2n`-th derivative at `0` of the e.g.f. `exp(exp x + exp(-x) - 2)`. -/
noncomputable def a (n : ℕ) : ℝ :=
  iteratedDeriv (2 * n) (fun x : ℝ => Real.exp (Real.exp x + Real.exp (-x) - 2)) 0

/-- The modified Bessel function of the first kind `I_k(x)`, for `k : ℕ`, by its power series. -/
noncomputable def besselI (k : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, (x / 2) ^ (2 * m + k) / ((m.factorial : ℝ) * ((m + k).factorial : ℝ))

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ s : ℝ, HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (2 * n) * besselI (k + 1) 2) s ∧
        a n = 2 * Real.exp (-2) * s := by
  sorry

end OMA.S_oeis_a000807
