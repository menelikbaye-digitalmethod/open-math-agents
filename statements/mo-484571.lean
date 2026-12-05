import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Defs

/-!
# Does the Leech lattice predict the genus `70` of the buckyball surface?

Source: https://mathoverflow.net/questions/484571
Credit: @yhay81

The question asks whether the genus `70` of the buckyball surface is related to the Leech
lattice, recalling the identity `1² + 2² + ⋯ + 24² = 70²`. The only comment says: "It is
apparently the case that `∑_{n=1}^{24} n^{2p} ≡ 0 (mod 70²)` for `p = 1` and all primes
`p > 3`." That congruence is stated here, for `p = 1` and for every prime `p > 3`.

Not stated here: the question itself (any relation between the genus `70` and the Leech
lattice).
-/

namespace OMA.S_mo_484571

/-- `70² ∣ 1^{2p} + 2^{2p} + ⋯ + 24^{2p}` for `p = 1` and for every prime `p > 3`. -/
theorem main :
    70 ^ 2 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * 1) ∧
      ∀ p : ℕ, p.Prime → 3 < p → 70 ^ 2 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p) := by
  sorry

end OMA.S_mo_484571
