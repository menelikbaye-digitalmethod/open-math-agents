import Mathlib

/-!
# A358149: First of four consecutive primes p, q, r, s with (2p+q)/5 and (r+2s)/5 prime

Source: https://oeis.org/A358149

Dickson's conjecture implies there are infinitely many quadruples of consecutive primes
`p, q, r, s` such that `(2*p + q) / 5` and `(r + 2*s) / 5` are prime integers.
-/

namespace OMA.S_oeis_a358149

theorem main :
    {k : ℕ |
      let p := Nat.nth Nat.Prime k
      let q := Nat.nth Nat.Prime (k + 1)
      let r := Nat.nth Nat.Prime (k + 2)
      let s := Nat.nth Nat.Prime (k + 3)
      5 ∣ 2 * p + q ∧ ((2 * p + q) / 5).Prime ∧
      5 ∣ r + 2 * s ∧ ((r + 2 * s) / 5).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a358149
