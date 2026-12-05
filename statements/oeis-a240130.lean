import Mathlib

/-!
# A240130: Least prime of the form prime(n)^2 + k^2, or 0 if none

Source: https://oeis.org/A240130

Conjectured (under Bunyakovsky's conjecture) that `a(n) > 0` for all `n >= 1`, i.e. for every
prime `p` there exists a natural number `k` such that `p^2 + k^2` is prime.
-/

namespace OMA.S_oeis_a240130

theorem main : ∀ p : ℕ, p.Prime → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  sorry

end OMA.S_oeis_a240130
