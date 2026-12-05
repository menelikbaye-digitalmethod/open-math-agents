import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs

/-!
# Sparse counts of Lemoine–Levy representations of powers of three

Source: Vladimir Shevelev, OEIS A152461, https://oeis.org/A152461 (CC BY-SA 4.0).
Credit: @OriRune

The conjecture concerns the absence of a subsequence of distinct powers of three
whose representation counts are `O(N ^ v)` for some exponent `v < 1 / 2`.
The undoubled and doubled prime have different roles. The source considers distinct
primes, and the doubled prime determines a representation uniquely.
-/

namespace OMA.S_oeis_a152461

open Filter

/-- Count representations `N = p + 2*q` with distinct primes `p` and `q`. -/
def representationCount (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun q =>
    2 * q ≤ N ∧ q.Prime ∧ (N - 2 * q).Prime ∧ N - 2 * q ≠ q).card

theorem main :
    ¬ ∃ (n : ℕ → ℕ) (v C : ℝ), StrictMono n ∧ (∀ k, 0 < n k) ∧
      v < 1 / 2 ∧ 0 < C ∧
      ∀ᶠ k in atTop,
        (representationCount (3 ^ n k) : ℝ) ≤ C * Real.rpow ((3 : ℝ) ^ n k) v := by
  sorry

end OMA.S_oeis_a152461
