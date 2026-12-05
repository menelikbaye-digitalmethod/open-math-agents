import Mathlib

/-!
# OEIS A328133: Exponential (2,4)-perfect numbers are Zumkeller numbers

Source: https://oeis.org/A328133
Credit: Sudharsan Rajendiran

A328133 lists the exponential (2,4)-perfect numbers: numbers `m` such that
`esigma(esigma(m)) = 4m`, where `esigma(m)` is the sum of exponential divisors of `m` (A051377)
(data: 540, 3780, 5940, 7020, ...). Ivan N. Ianakiev conjectured (Oct 05 2019) that the sequence
is a subsequence of A083207, the Zumkeller numbers (numbers whose divisors can be partitioned
into two disjoint sets with equal sum); tested for the first 659 terms.

Conventions: the exponential divisors of `m = Prod p^e` are the `Prod p^b` with `b ∣ e` for every
`p`, so `esigma` is multiplicative with `esigma(p^e) = Sum_{b ∣ e} p^b` and `esigma(1) = 1`; we
define it by this product formula over the prime factorization. Being Zumkeller is stated as the
existence of a subset of the divisors whose sum is half of the sum of all divisors (its complement
in the divisors is then the other part).
-/

namespace OMA.S_oeis_a328133

/-- `esigma m`: the sum of the exponential divisors of `m` (A051377). -/
def esigma (m : ℕ) : ℕ :=
  m.factorization.prod fun p e => ∑ b ∈ e.divisors, p ^ b

/-- `m` is a Zumkeller number (A083207): its divisors split into two sets with equal sums. -/
def IsZumkeller (m : ℕ) : Prop :=
  ∃ s ⊆ m.divisors, 2 * ∑ d ∈ s, d = ∑ d ∈ m.divisors, d

theorem main : ∀ m : ℕ, 0 < m → esigma (esigma m) = 4 * m → IsZumkeller m := by
  sorry

end OMA.S_oeis_a328133
