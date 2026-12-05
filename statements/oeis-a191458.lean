import Mathlib

/-!
# A191458: Primes p such that the polynomial x^2+x+p generates only primes for x=1..11.

Source: https://oeis.org/A191458
Credit: @chmillera-hub

The entry records that the conjecture of Dickson implies that this sequence is infinite. The
statement below is that infinitude.

The first terms are `17` and `41`.
-/

namespace OMA.S_oeis_a191458

/-- There are infinitely many primes `p` such that `x ^ 2 + x + p` is prime for every `x` from
`1` to `11`. -/
theorem main : {p : ℕ | p.Prime ∧
    ∀ x : ℕ, 1 ≤ x → x ≤ 11 → (x ^ 2 + x + p).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a191458
