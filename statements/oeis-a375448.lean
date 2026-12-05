import Mathlib

/-!
# OEIS A375448: asymptotics conjecture

Source: https://oeis.org/A375448

Credit: @max-otc

Claim: a is the sequence of coefficients of the g.f. A(x) such that, for every n ≥ 1, the sum of the first n
coefficients (of x^0, ..., x^(n-1)) of A(x/n)^n equals n^2. Conjecture (Kotesovec):
a(n) ~ c * n^(n+1) with c = (exp(1)-1)/exp(3*exp(-1)) = 0.56988911686...
Conventions: offset 0; the sequence is characterized by the defining property (it is uniquely determined, a 0 = 1),
stated as a hypothesis on a : ℕ → ℝ. The coefficients of A(x/n) are a i / n^i.
Not stated here: the numerical value of c beyond the closed form.
-/

namespace OMA.S_oeis_a375448

/-- The defining property: for all n ≥ 1, the sum of the coefficients of x^0..x^(n-1) in A(x/n)^n is n^2. -/
def IsA375448 (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.range n,
      PowerSeries.coeff k ((PowerSeries.mk fun i => a i / (n : ℝ) ^ i) ^ n) = (n : ℝ) ^ 2

theorem main : ∀ a : ℕ → ℝ, IsA375448 a →
    Asymptotics.IsEquivalent Filter.atTop a
      (fun n : ℕ => ((Real.exp 1 - 1) / Real.exp (3 * Real.exp (-1))) * (n : ℝ) ^ (n + 1)) := by
  sorry

end OMA.S_oeis_a375448
