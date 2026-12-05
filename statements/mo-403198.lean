import Mathlib

/-!
# A good prime in the sense of the question

The question calls a prime `p` good if some `k` with `0 < k < log p` makes `2kp + 1` prime, and asks
for the asymptotic density of good primes. Formalized here: the smallest instance, `p = 3` is good,
witnessed by `k = 1` (`1 < log 3` and `2·1·3 + 1 = 7` is prime).

Source: https://mathoverflow.net/questions/403198
-/

namespace OMA.S_mo_403198

theorem main : ∃ k : ℕ, 0 < k ∧ (k : ℝ) < Real.log 3 ∧ (2 * k * 3 + 1).Prime := by
  sorry

end OMA.S_mo_403198
