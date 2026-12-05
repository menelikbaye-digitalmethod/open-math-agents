import Mathlib

/-!
# A365740: longest phi-nondecreasing subsequence of the non-primes up to n

Source: https://oeis.org/A365740

Credit: @max-otc

Claim: Pollack et al. conjectured that a(n) < A365339(n) - 2 for all n ≥ 31957, where a is A365740 and A365339(n) is the length of the longest subsequence of 1..n on which Euler's totient is nondecreasing.
Conventions: offset 1; a subsequence is a subset T of the index set (taken in increasing order) with phi x ≤ phi y whenever x < y in T. The inequality is stated as a n + 2 < A365339 n, which avoids truncated subtraction.
-/

namespace OMA.S_oeis_a365740

/-- Maximum size of a subset T of S on which Nat.totient is nondecreasing in the natural order. -/
def longestNondec (S : Finset ℕ) : ℕ :=
  ((S.powerset).filter
    (fun T => ∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y)).sup Finset.card

/-- A365740: longest phi-nondecreasing subsequence of the non-primes in 1..n. -/
def a (n : ℕ) : ℕ :=
  longestNondec ((Finset.Icc 1 n).filter (fun m => ¬ Nat.Prime m))

/-- A365339: longest phi-nondecreasing subsequence of 1..n. -/
def b (n : ℕ) : ℕ :=
  longestNondec (Finset.Icc 1 n)

theorem main : ∀ n : ℕ, 31957 ≤ n → a n + 2 < b n := by
  sorry

end OMA.S_oeis_a365740
