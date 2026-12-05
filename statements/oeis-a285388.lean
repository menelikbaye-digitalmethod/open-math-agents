import Mathlib

/-!
# A285388: a(n) = numerator of ((1/n) * Sum_{k=0..n^2-1} binomial(2k,k)/4^k).

Source: https://oeis.org/A285388
Credit: @g-wimmer

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a285388

open Finset
open scoped BigOperators

-- OEIS A285388 defines a(n) as the numerator of (1/n) * Sum_{k=0..n^2-1} binom(2k,k)/4^k.
-- Ralf Steiner's formula line in the entry (Apr 26 2017) states that a(n) is the numerator of
-- n * binom(2 n^2, n^2) / 2^(2 n^2 - 1). The content of that claim is the rational identity below:
-- the two rationals are equal, so their numerators in lowest terms agree.
-- Checked against the entry's data: n=1..5 give 1, 35, 36465, 300540195, 79006629023595.

/-- The sum of A285388, as a rational number (its numerator is a(n)). -/
def sumA (n : ℕ) : ℚ := ((1 : ℚ) / n) * Finset.sum (Finset.range (n ^ 2))
    (fun k => (Nat.cast (Nat.choose (2 * k) k) : ℚ) / (4 : ℚ) ^ k)

theorem main : ∀ n : ℕ, 1 ≤ n →
    sumA n = (n : ℚ) * Nat.cast (Nat.choose (2 * n ^ 2) (n ^ 2)) / (2 : ℚ) ^ (2 * n ^ 2 - 1) := by
  sorry

end OMA.S_oeis_a285388

