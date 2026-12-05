import Mathlib

/-!
# A Wolstenholme-type test with no pseudoprimes (OEIS A332786)

Source: https://oeis.org/A332786 (CC BY-SA 4.0).
Credit: @timehub-uk

`A332786(n)` is the numerator of `-1/n + ∑_{k=1}^{n} 2^(k-1)/k`. The entry notes that `p^2`
divides `A332786(p)` for every prime `p > 3`, so `m^2 ∣ A332786(m)` is a test that every prime
`p > 3` passes. It conjectures that there are no pseudoprimes for this test: no composite `m` with
`m^2 ∣ A332786(m)`. That is `main`.

Formalization notes:
* `a n` is the numerator, in lowest terms, of the rational number `-1/n + ∑_{k=1}^{n} 2^(k-1)/k`.
* The entry does not say which pseudoprimes it means. Its comments define a weak pseudoprime as a
  composite `m` with `m ∣ A332786(m)`, and the test is passed by the primes `p > 3`; so a
  pseudoprime here is a composite `m` with `m^2 ∣ A332786(m)`, and `main` excludes every composite.
  This also covers any narrower reading, such as base-`2` Fermat pseudoprimes.
* Checked numerically for `m ≤ 1500`: no composite `m` has `m^2 ∣ A332786(m)`, every prime
  `5 ≤ p ≤ 1500` has `p^2 ∣ A332786(p)`, and the first twenty terms agree with the DATA.
-/

namespace OMA.S_oeis_a332786

/-- `A332786(n)`: the numerator of `-1/n + ∑_{k=1}^{n} 2^(k-1)/k`. -/
def a (n : ℕ) : ℤ :=
  ((-1 / n : ℚ) + ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ (k - 1) / k).num

/-- The conjecture of OEIS A332786: no composite `m` has `m^2 ∣ A332786(m)`. -/
theorem main : ∀ m : ℕ, 1 < m → ¬ m.Prime → ¬ ((m : ℤ) ^ 2 ∣ a m) := by
  sorry

end OMA.S_oeis_a332786
