import Mathlib.RingTheory.PowerSeries.Log

/-!
# A370382: Array A(n,k) = A(n-1,k+1) + (k+1)*Sum_{j=0..k} binomial(k,j)*A(n-1,j), A(0,k) = 1

Source: https://oeis.org/A370382
Credit: @marcusbuffett

Conjecture (Mikhail Kurkov, Apr 25 2024), recorded in A370382: A(n,0) = A249833(n+1),
where A249833 has e.g.f. B with B(0) = 1 and B' = B + B^2*log(B). Here R n k is A(n,k).

The definitions below follow the companion entry https://oeis.org/A249833, where the same
conjecture is recorded.

 Sources: https://oeis.org/A249833 and https://oeis.org/A370382
-/

open scoped BigOperators

namespace OMA.S_oeis_a370382

def R : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, q => R n (q + 1) + (q + 1) * ∑ j ∈ Finset.range (q + 1), q.choose j * R n j

theorem main :
    ∀ B : PowerSeries ℚ, B.constantCoeff = 1 →
      PowerSeries.derivative (R := ℚ) B = B + B ^ 2 * PowerSeries.logOf B →
      ∀ n : ℕ, (R n 0 : ℚ) = ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) B := by
  sorry

end OMA.S_oeis_a370382
