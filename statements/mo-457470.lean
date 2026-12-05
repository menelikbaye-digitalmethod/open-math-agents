import Mathlib

/-!
# The closest product of two prime powers below a bound
Source: https://mathoverflow.net/questions/457470

For each admissible exponent of the second prime, use an integer division
and an integer logarithm to find the largest admissible power of the first.
Taking the largest of these candidates computes the closest product at
or below the bound without any real logarithms or fractional parts.
-/

namespace OMA.S_mo_457470

def closest (p q N : ℕ) : ℕ :=
  (Finset.range (Nat.log q N + 1)).sup fun b => p ^ Nat.log p (N / q ^ b) * q ^ b

theorem main : ∀ p q N : ℕ, p.Prime → q.Prime → p ≠ q → 0 < N →
    IsGreatest {m : ℕ | m ≤ N ∧ ∃ a b : ℕ, m = p ^ a * q ^ b} (closest p q N) := by
  sorry

end OMA.S_mo_457470
