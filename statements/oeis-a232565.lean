import Mathlib

/-!
# A232565: a(n) is the smallest k such that 2^(2^n) - 2^k - 1 is prime, or -1 if no such k exists

Source: https://oeis.org/A232565 (Charles R Greathouse IV, Nov 26 2013; comments by
Thomas Ordowski, Jan 24 2024).

Comment: for n > 2 the prime P(n) = 2^(2^n) - 2^a(n) - 1 is a de Polignac number.
It seems that if n > 6, then |P(n)-2^m| is composite for every natural m and
P(n)*2^m-1 is composite (quoted from the entry).

Formalization. For every n > 6 for which a(n) exists (k is the least natural number with
2^(2^n) - 2^k - 1 prime), with P = 2^(2^n) - 2^k - 1, every natural number m (m = 0
included) gives a composite |P - 2^m| and a composite P * 2^m - 1, where composite means
greater than 1 and not prime. If a(n) = -1 (no such k), the comment says nothing about n,
and the statement is vacuous for it. (Natural-number subtraction in P does not truncate:
a prime is at least 2, so 2^k + 1 < 2^(2^n) for the relevant k.)
-/

namespace OMA.S_oeis_a232565

/-- `x` is composite: greater than 1 and not prime. -/
def IsComposite (x : ℕ) : Prop := 1 < x ∧ ¬ x.Prime

/-- The candidate 2^(2^n) - 2^k - 1. -/
def cand (n k : ℕ) : ℕ := 2 ^ (2 ^ n) - 2 ^ k - 1

theorem main :
    ∀ n : ℕ, 6 < n → ∀ k : ℕ, IsLeast {j : ℕ | (cand n j).Prime} k →
      ∀ m : ℕ, IsComposite (((cand n k : ℤ) - 2 ^ m).natAbs) ∧
        IsComposite (cand n k * 2 ^ m - 1) := by
  sorry

end OMA.S_oeis_a232565
