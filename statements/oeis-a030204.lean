import Mathlib

/-!
# OEIS A030204: asymptotic mean square of coefficients

Source: https://oeis.org/A030204

Credit: @max-otc

Claim: with a(n) the coefficient of x^n in Product_{k>0} (1 - x^k)(1 - x^(2k)) (offset 0), Sum_{k=1..n} a(k)^2 ~ E * n, where E = 2*log(1+sqrt 2) (Kotesovec's conjecture E = A244920).
Convention: a(n) is read from the product truncated at k = n, which is exact for coefficient n. The sum runs over k = 1..n, and `~` is stated as `Asymptotics.IsEquivalent` with E * n.
-/

namespace OMA.S_oeis_a030204

/-- A030204: coefficient of x^n in the product over k of (1 - x^k)(1 - x^(2k)); factors with k > n do not affect it. -/
noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff n
    (∏ k ∈ Finset.Icc 1 n,
      ((1 - PowerSeries.X ^ k) * (1 - PowerSeries.X ^ (2 * k)) : PowerSeries ℤ))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ((a k : ℝ)) ^ 2)
      (fun n : ℕ => (2 * Real.log (1 + Real.sqrt 2)) * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a030204
