import Mathlib

/-!
# OEIS A279487: indices of zero coefficients of Product_{k>=1} (1 - x^(k^4))

Source: https://oeis.org/A279487
Credit: Sudharsan Rajendiran

A279485 is the expansion of `Product_{k>=1} (1 - x^(k^4))`; A279487 lists the indices `k` with
`A279485(k) = 0`. Vaclav Kotesovec's entry (Dec 13 2016) conjectures that the last term is
`a(1040799) = 64674419`, i.e. there are no further zero coefficients beyond index 64674419
(tested for `k < 150000000`).

Conventions: expanding the product, the coefficient of `x^n` is the sum of `(-1)^|s|` over all
finite sets `s` of positive integers with `∑_{i ∈ s} i^4 = n` (the number of partitions of `n` into an
even number of distinct fourth powers minus those into an odd number); such `s` lie in `[1, n]`.
The conjecture is stated as: the set of zero indices has greatest element 64674419 and has exactly
1040799 elements (so 64674419 is its 1040799-th and final term).
-/

namespace OMA.S_oeis_a279487

/-- A279485(n): the coefficient of `x^n` in `Product_{k>=1} (1 - x^(k^4))`. -/
def c (n : ℕ) : ℤ :=
  ∑ s ∈ (Finset.Icc 1 n).powerset.filter (fun s => ∑ i ∈ s, i ^ 4 = n), (-1 : ℤ) ^ s.card

/-- Conjecture: the zero coefficients of A279485 occur at exactly 1040799 indices, the largest being
64674419. -/
theorem main : IsGreatest {k : ℕ | c k = 0} 64674419 ∧ Set.ncard {k : ℕ | c k = 0} = 1040799 := by
  sorry

end OMA.S_oeis_a279487
