import Mathlib

/-!
The question asks for upper bounds on G(n), the largest number that is not a sum of prime powers
larger than n. Its own bound takes two prime powers p, q between n and 2n and uses that pq - p - q
is the largest number not of the form xp + yq. This file states that fact for coprime m, n > 1:
m·n - m - n is not of the form x·m + y·n with x, y ≥ 0, and every larger number is.

Source: https://mathoverflow.net/questions/165616
-/

namespace OMA.S_mo_165616

/-- For coprime m, n > 1, the largest number that is not x·m + y·n (x, y ≥ 0) is m·n - m - n. -/
theorem main : ∀ m n : ℕ, Nat.Coprime m n → 1 < m → 1 < n →
    (¬ ∃ x y : ℕ, x * m + y * n = m * n - m - n) ∧
      ∀ k : ℕ, m * n - m - n < k → ∃ x y : ℕ, x * m + y * n = k := by
  sorry

end OMA.S_mo_165616
