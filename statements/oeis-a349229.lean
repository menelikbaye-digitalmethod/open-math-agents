import Mathlib

/-!
# OEIS A349229: a(n) = Sum_{k=1..n} (-1)^Omega(k) * (-1)^Omega(k+1)

Source: https://oeis.org/A349229
Credit: @max-otc

The claim is the conjecture a(n) = o(n), i.e. a(n)/n tends to 0 as n tends to infinity.
Conventions: offset 1, and a(n) is the sum over k from 1 to n. Omega is the number of
prime factors counted with multiplicity (A001222). The values are integers and are cast to ℝ
for the asymptotic statement.
-/

namespace OMA.S_oeis_a349229

/-- A349229: `a n = ∑_{k=1}^{n} (-1)^Ω(k) * (-1)^Ω(k+1)`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n,
    (-1 : ℤ) ^ (ArithmeticFunction.cardFactors k) * (-1 : ℤ) ^ (ArithmeticFunction.cardFactors (k + 1))

/-- The conjecture: `a(n) = o(n)`. -/
theorem main :
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => ((a n : ℤ) : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  sorry

end OMA.S_oeis_a349229
