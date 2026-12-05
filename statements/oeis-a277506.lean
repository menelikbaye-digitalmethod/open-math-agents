import Mathlib

/-!
# A277506: Expansion of e.g.f. 1/((1+LambertW(-x))*(1-x)).

Claim: with W(-x) = -T, where T is the power series with T(0) = 0 and T = x * exp(T)
(so that 1 + W(-x) = 1 - T), a(n) = n! * [x^n] 1/((1-T)(1-x)) for all n ≥ 0 (offset 0),
where a(n) = Σ_{k=0}^{n} n!/k! * k^k (a(0)=1, a(1)=2, ...).

Source: https://oeis.org/A277506
-- Credit: @max-otc
-/

namespace OMA.S_oeis_a277506

/-- A277506(n) = Σ_{k=0}^{n} n!/k! * k^k, with n!/k! = n.descFactorial (n-k). -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.descFactorial (n - k) * k ^ k

theorem main :
    ∀ T : PowerSeries ℚ,
      PowerSeries.constantCoeff T = 0 →
      PowerSeries.HasSubst T →
      T = PowerSeries.X * PowerSeries.subst T (PowerSeries.exp ℚ) →
      ∀ n : ℕ,
        (n.factorial : ℚ) *
          PowerSeries.coeff n (((1 - T) * (1 - PowerSeries.X))⁻¹) = (a n : ℚ) := by
  sorry

end OMA.S_oeis_a277506
