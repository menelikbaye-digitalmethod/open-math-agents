import Mathlib

/-!
# OEIS A388268: Numbers k with tau(k) >= numerator(sigma(k)/k) are nondeficient (after 1)

Source: https://oeis.org/A388268
Credit: Sudharsan Rajendiran

A388268 (Antti Karttunen, Sep 2025) lists the numbers `k` for which `A000005(k) ≥ A017665(k)`,
where `A000005` is the number of divisors function and `A017665` is the numerator of the abundancy
ratio `sigma(k)/k` (data: 1, 6, 24, 28, 84, 120, ...). The entry states: after the initial 1,
conjectured to be a subsequence of A023196, the nondeficient numbers (`sigma(k) ≥ 2k`).

Conventions: `tau k = k.divisors.card`, `sigma k = ∑ d ∈ k.divisors, d`, and the numerator of
`sigma(k)/k` is `Rat.num` of the rational number `(sigma k : ℚ) / k` (in lowest terms). The
statement: every `k > 1` with `tau(k) ≥ numerator(sigma(k)/k)` satisfies `sigma(k) ≥ 2k`.
-/

namespace OMA.S_oeis_a388268

/-- The numerator of the abundancy ratio `sigma(k)/k` (A017665). -/
def abNum (k : ℕ) : ℤ := (((∑ d ∈ k.divisors, d : ℕ) : ℚ) / (k : ℚ)).num

theorem main : ∀ k : ℕ, 1 < k → abNum k ≤ (k.divisors.card : ℤ) →
    2 * k ≤ ∑ d ∈ k.divisors, d := by
  sorry

end OMA.S_oeis_a388268
