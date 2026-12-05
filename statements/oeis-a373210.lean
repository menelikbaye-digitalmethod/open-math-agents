import Mathlib

/-!
# A373210: least k with 2^k + 2n + 1 the first prime above 2^k

Source: https://oeis.org/A373210
Credit: @jarrettbranch

A373210 is the least `k` such that the smallest prime `>= 2^k` is `2^k + 2*n + 1`, or `-1` if no
such `k` exists: `0, 3, 5, 10, 9, 29, ...`. The entry records: *Conjecture: a(n) != -1 if 2*n + 1
is not a Sierpiński number. In other words, if 2*n + 1 is not a Sierpiński number, then there
exists some k >= 1 such that 2^k + 1, 2^k + 3, ..., 2^k + 2*n - 1 are all composite while
2^k + 2*n + 1 is prime.*

Conventions:
* `main` uses the entry's second ("in other words") form, with `k ≥ 1` as stated there.
  "Composite" is "not prime" here, since all these numbers are at least 3.
* A Sierpiński number is an odd positive integer `s` such that `s * 2^m + 1` is composite for every
  `m ≥ 1`.
-/

namespace OMA.S_oeis_a373210

/-- `s` is a Sierpiński number: `s` is odd and `s * 2^m + 1` is not prime for every `m ≥ 1`. -/
def IsSierpinski (s : ℕ) : Prop := Odd s ∧ ∀ m : ℕ, 1 ≤ m → ¬ (s * 2 ^ m + 1).Prime

/-- OEIS A373210 conjecture: if `2n + 1` is not a Sierpiński number, then for some `k ≥ 1` the
numbers `2^k + 1, 2^k + 3, ..., 2^k + 2n - 1` are composite and `2^k + 2n + 1` is prime. -/
theorem main : ∀ n : ℕ, ¬ IsSierpinski (2 * n + 1) → ∃ k : ℕ, 1 ≤ k ∧
    (∀ j : ℕ, j < n → ¬ (2 ^ k + 2 * j + 1).Prime) ∧ (2 ^ k + 2 * n + 1).Prime := by
  sorry

end OMA.S_oeis_a373210
