import Mathlib

/-!
# Digit sums of multiples: the pair 10^(t-1) + 1, 10^t + 1

Source: https://mathoverflow.net/questions/94704 (MathOverflow question 94704, CC BY-SA).

Let s(n) be the decimal digit sum of n. Question 1 of the post asks for the smallest
M = M(N) such that for every pair 1 ≤ a < b ≤ N there is n with 1 ≤ n ≤ M and
s(na) ≠ s(nb). The answer (score 2) gives a lower bound for N = 10^t + 1: for
a = 10^(t-1) + 1 and b = 10^t + 1 the minimal n with s(na) ≠ s(nb) is 10^(t-1) + 9, so
M(N) is at least of that size.

This file formalizes that claim of the answer, for every t ≥ 2: the least n ≥ 1 with
s(n (10^(t-1) + 1)) ≠ s(n (10^t + 1)) is 10^(t-1) + 9, and consequently every M with the
property of question 1 for N = 10^t + 1 satisfies M ≥ 10^(t-1) + 9.

Reading choices:
- `s n` is the sum of `Nat.digits 10 n`.
- The restriction t ≥ 2 is needed: for t = 1 (a = 2, b = 11) the least such n is 5, not 10, so
  the answer's formula is read for t ≥ 2, where it is correct.
- The answer writes that M(N) is greater than 10^(t-1) + 9; what its argument gives, and what
  is stated here, is M(N) ≥ 10^(t-1) + 9.

Status: proved by us from the digit structure of these products (no carries occur below
n = 10^(t-1) + 9); we also checked t = 2, ..., 5 numerically. The April 2024 Stack Exchange
data dump was used; later answers were not seen.

Not stated: the exact value or asymptotics of M(N) (the answer only conjectures M(N) ≤ N),
and questions 2 and 3 of the post.
-/

namespace OMA.S_mo_94704

/-- The decimal digit sum. -/
def s (n : ℕ) : ℕ := (Nat.digits 10 n).sum

theorem main : ∀ t : ℕ, 2 ≤ t →
    IsLeast {n : ℕ | 1 ≤ n ∧ s (n * (10 ^ (t - 1) + 1)) ≠ s (n * (10 ^ t + 1))} (10 ^ (t - 1) + 9) ∧
    ∀ M : ℕ, (∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 10 ^ t + 1 → ∃ n, 1 ≤ n ∧ n ≤ M ∧ s (n * a) ≠ s (n * b)) →
      10 ^ (t - 1) + 9 ≤ M := by
  sorry

end OMA.S_mo_94704
