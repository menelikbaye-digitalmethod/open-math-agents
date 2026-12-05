import Mathlib

/-!
# OEIS A374167: every integer > 1 appears

Source: https://oeis.org/A374167

Credit: @max-otc

a(n) is the largest k such that the binary representation of prime(n), read as a base-b numeral, is prime for every b in 2..k. Offset is 1, with prime(1) = 2.
Conjecture: every integer m > 1 equals a(n) for some n ≥ 1.
Convention: a(n) is (least b ≥ 2 where the value is not prime) minus 1. That least b exists and is at most prime(n)+2, because b = prime(n)+2 gives a composite value divisible by prime(n).
-/

namespace OMA.S_oeis_a374167

/-- Value of the binary digits of the n-th prime (1-indexed) read in base b. -/
noncomputable def val (n b : ℕ) : ℕ := Nat.ofDigits b (Nat.digits 2 (Nat.nth Nat.Prime (n - 1)))

/-- a(n): one less than the least base b ≥ 2 where the value is not prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {b : ℕ | 2 ≤ b ∧ ¬ (val n b).Prime} - 1

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a374167
