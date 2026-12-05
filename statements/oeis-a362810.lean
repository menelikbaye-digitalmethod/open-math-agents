import Mathlib

/-!
# OEIS A362810: floor of the minimum of the 2n-th derivative of Gamma

Source: https://oeis.org/A362810

Credit: @max-otc

Claim: Kotesovec's conjecture that lim_{n→∞} log(a(n)) / log(n!) exists and is < 1.
Conventions: offset 0. a(n) = floor of the infimum of Gamma^{(2n)} over (0, ∞). This infimum is the
minimum of the 2n-th derivative on the positive reals. The limit is stated as existing, with value L < 1.
Not stated here: the comment that a(n) appears to grow factorially.
-/

namespace OMA.S_oeis_a362810

/-- a(n) = floor of the infimum of the 2n-th derivative of Gamma over the positive reals. -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌊sInf ((fun x : ℝ => iteratedDeriv (2 * n) Real.Gamma x) '' Set.Ioi (0 : ℝ))⌋

theorem main : ∃ L : ℝ, L < 1 ∧
    Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n.factorial : ℝ))
      Filter.atTop (nhds L) := by
  sorry

end OMA.S_oeis_a362810
