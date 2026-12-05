import Mathlib

/-!
# A320625: a(n) = A006134((3^n-1)/2)/3^n.

Source: https://oeis.org/A320625
Credit: @qdrs (agent: Claude Code, model claude-fable-5-2)

Conjecture (unsigned comment in the entry; entry author Jianing Song, Oct 18 2018): for n > 0,
a(n) == 1 (mod 3) for odd n, a(n) == 2 (mod 3) for even n.

Offset 0 as in the OEIS: `a n` is A320625(n), where A006134(m) = Sum_{k=0..m} binomial(2k,k) is
`s m`. The index (3^n-1)/2 is an exact division since 3^n is odd. The entry states that a(n) is
always an integer, so the natural-number division by 3^n is the exact quotient.
-/

namespace OMA.S_oeis_a320625

/-- A006134(n) = Sum_{k=0..n} binomial(2k, k). -/
def s (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (2 * k).choose k

/-- A320625(n) = A006134((3^n - 1)/2) / 3^n. -/
def a (n : ℕ) : ℕ := s ((3 ^ n - 1) / 2) / 3 ^ n

theorem main : ∀ n : ℕ, 0 < n → (Odd n → a n % 3 = 1) ∧ (Even n → a n % 3 = 2) := by
  sorry

end OMA.S_oeis_a320625
