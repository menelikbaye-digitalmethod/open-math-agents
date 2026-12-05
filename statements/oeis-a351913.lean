import Mathlib

/-!
# OEIS A351913: least k such that A352483(k) = n; the value a(102)

Source: https://oeis.org/A351913
Credit: Sudharsan Rajendiran

A352483(k) is the numerator of `1/d - 1/k = (k - d)/(k d)`, where `d` is the number of divisors
of `k`. A351913(n) is the least `k` such that A352483(k) = n, or `-1` if no such `k` exists.
The entry asks for the value of a(102), and Paolo Xausa conjectured (Aug 16 2022) that a(102)
and all values marked Unknown in the a-file equal `-1`. We state the a(102) part: no positive
`k` has A352483(k) = 102. (The Unknown values of the a-file are not listed in the entry itself
and are not included.)

Conventions: the numerator is `Rat.num` of `1/d - 1/k` computed in `ℚ`, with
`d = k.divisors.card`.
-/

namespace OMA.S_oeis_a351913

/-- A352483(k): the numerator of `1/d(k) - 1/k`. -/
def num (k : ℕ) : ℤ := ((1 : ℚ) / (k.divisors.card : ℚ) - 1 / (k : ℚ)).num

theorem main : ∀ k : ℕ, 1 ≤ k → num k ≠ 102 := by
  sorry

end OMA.S_oeis_a351913
