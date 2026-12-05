import Mathlib

/-!
# OEIS A091137: Hirzebruch numbers and the series reversion of Polylog(2, x)

Source: https://oeis.org/A091137
Credit: Sudharsan Rajendiran

A091137 (offset 0): the Hirzebruch numbers `a(n) = Product_{2 <= p <= n+1, p prime} p^floor(n/(p-1))`.
Benedict W. J. Irwin conjectured (Jan 05 2017) that these are the denominators of the series
reversion of the sequence with e.g.f. `Polylog(2, x) = Sum_{k >= 1} x^k / k^2`.

Conventions: the series reversion is the power series `G` over `ℚ` with zero constant term and
`Polylog(2, G(x)) = x` (it is unique, since `Polylog(2, x)` has zero constant term and linear
coefficient `1`); we take `G` as a hypothesis of the theorem. Reading `G` as an e.g.f., its
coefficient sequence is `k! * [x^k] G` for `k ≥ 1`, and the conjecture (matching the indexing of the
data, checked numerically for `n ≤ 21`) is that the reduced denominator of `(n+1)! * [x^(n+1)] G`
equals `a(n)` for every `n ≥ 0`. The product over primes is taken over
`(Finset.range (n + 2)).filter Nat.Prime`.
-/

namespace OMA.S_oeis_a091137

/-- A091137(n): the n-th Hirzebruch number. -/
def a (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime, p ^ (n / (p - 1))

/-- The power series `Polylog(2, x) = Sum_{k >= 1} x^k / k^2` over `ℚ`. -/
noncomputable def Li2 : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else 1 / ((k : ℚ) ^ 2)

open PowerSeries in
theorem main :
    ∀ G : PowerSeries ℚ, constantCoeff G = 0 → PowerSeries.subst G Li2 = X →
      ∀ n : ℕ, (((n + 1).factorial : ℚ) * coeff (n + 1) G).den = a n := by
  sorry

end OMA.S_oeis_a091137
