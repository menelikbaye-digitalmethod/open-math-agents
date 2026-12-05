import Mathlib

/-!
# OEIS A397045: sums of square roots in [n, n+1)

Source: https://oeis.org/A397045

Credit: @max-otc

Claim: log a(n) ~ k * n^(2/3) for some constant k > 0, where a(n) is the number of distinct real numbers in [n, n+1) that are finite sums of square roots of positive integers (repetitions allowed). Offset is 1; the asymptotic is as n tends to infinity.
Not stated here: the 'possibly k = (81*zeta(3)/Pi^2)^(1/3) = 2.1447...' guess for the value of k.
-/

namespace OMA.S_oeis_a397045

/-- `a n` is the number of distinct reals in `[n, n+1)` that equal a finite sum
(with repetition allowed) of square roots of positive integers. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : ℝ | (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 ∧
    ∃ s : Multiset ℕ, (∀ k ∈ s, 1 ≤ k) ∧ x = (s.map (fun k => Real.sqrt (k : ℝ))).sum}

theorem main : ∃ k : ℝ, 0 < k ∧
    Filter.Tendsto (fun n : ℕ => Real.log (a n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3))
      Filter.atTop (nhds k) := by
  sorry

end OMA.S_oeis_a397045
