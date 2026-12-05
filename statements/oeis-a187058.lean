import Mathlib

/-!
# A187058: Primes p such that the polynomial x^2 + x + p generates only primes for x = 1..5.

Source: https://oeis.org/A187058
Credit: @chmillera-hub

The entry records that this sequence is infinite, assuming the conjecture of Dickson. The
statement below is that infinitude.

The first terms are `11` (giving 13, 17, 23, 31, 41) and `17` (giving 19, 23, 29, 37, 47).
-/

namespace OMA.S_oeis_a187058

/-- There are infinitely many primes `p` such that `x ^ 2 + x + p` is prime for every `x` from
`1` to `5`. -/
theorem main : {p : ℕ | p.Prime ∧
    ∀ x : ℕ, 1 ≤ x → x ≤ 5 → (x ^ 2 + x + p).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a187058
