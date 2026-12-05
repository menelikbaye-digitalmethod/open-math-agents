import Mathlib

/-!
# Convergence of the series of Bessel functions sum_{n>=0} J_0(n)

Source: https://mathoverflow.net/questions/351975
-- Credit: @max-otc

Question 1 of the source asks: does the series `sum_{n>=0} J_0(n)` converge, where `J_0` is the
Bessel function of the first kind of order 0?

Conventions: `J_0(x) = (1/π) ∫_0^π cos(x sin θ) dθ` (the integral representation, valid for all
real `x`). The series converges when its sequence of partial sums
`N ↦ ∑_{n<N} J_0(n)` (starting at `n = 0`) tends to a real limit. The series is not claimed to
converge absolutely. The numerical-computation part of the question is not formalized.
-/

namespace OMA.S_mo_351975

/-- The Bessel function of the first kind of order 0, via
`J_0(x) = (1/π) ∫_0^π cos(x sin θ) dθ`. -/
noncomputable def J0 (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)

theorem main :
    ∃ L : ℝ, Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, J0 (n : ℝ))
      Filter.atTop (nhds L) := by
  sorry

end OMA.S_mo_351975
