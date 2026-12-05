import Mathlib

/-!
# A087811: Oppermann's prime-interval conjecture

Source: https://oeis.org/A087811

The OEIS entry records Oppermann's 1882 conjecture as the chain of segments
`n^2 - n < p < n^2 < p < n^2 + n`: for every integer `n > 1`, there is a
prime in each of the two open intervals adjacent to `n^2`.
-/

namespace OMA.S_oeis_a087811

/-- Oppermann's conjecture: both open intervals around `n^2` contain a prime. -/
theorem main : ∀ n : ℕ, 1 < n →
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  sorry

end OMA.S_oeis_a087811
