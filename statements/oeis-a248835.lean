import Mathlib

/-!
# A248835: a(n) = n + A033677(n), where A033677(n) is the smallest divisor of n >= sqrt(n).

Source: https://oeis.org/A248835
Credit: @thatoneguy006

The conjecture stated here, from the entry:

  Conjecture: For n > 1 there is at least one prime in [n, a(n)] exclusive.

Definitions. A033677(n) is the least divisor d of n with d >= sqrt(n), i.e. with d^2 >= n
(for n >= 1 such d exist, e.g. d = n). With it, a(n) = n + A033677(n) gives the data
2, 4, 6, 6, 10, 9, 14, 12, 12, 15, ... The conjecture asks for a prime p with n < p < a(n).
-/

namespace OMA.S_oeis_a248835

/-- A033677: the smallest divisor `d` of `n` with `d^2 ≥ n`; for `n ≥ 1` the set is nonempty
(it contains `n`), so this is its least element. -/
noncomputable def A033677 (n : ℕ) : ℕ := sInf {d : ℕ | d ∣ n ∧ n ≤ d ^ 2}

/-- A248835(n) = n + A033677(n). -/
noncomputable def a (n : ℕ) : ℕ := n + A033677 n

/-- The conjecture: for `n > 1` there is a prime strictly between `n` and `a(n)`. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n := by
  sorry

end OMA.S_oeis_a248835
