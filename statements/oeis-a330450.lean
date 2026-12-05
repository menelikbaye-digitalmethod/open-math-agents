import Mathlib

/-!
# OEIS A330450: asymptotic conjecture (Kotesovec)

Source: https://oeis.org/A330450

Credit: @max-otc

Claim: a(n) ~ n! * (-1)^n * zeta(3) * n * exp(n) / (8 * (exp(1) - 1)^(n+2)) as n → ∞.
Conventions: offset 1. a(n) = Sum_{k=1..n} Stirling1(n,k) * (k-1)! * sigma_2(k), with signed Stirling numbers of the first kind (defined by recurrence). The asymptotic is stated in ℝ with Asymptotics.IsEquivalent at atTop.
-/

namespace OMA.S_oeis_a330450

/-- Signed Stirling numbers of the first kind. -/
def s : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => s n k - (n : ℤ) * s n (k + 1)

/-- A330450: a(n) = Sum_{k=1..n} Stirling1(n,k) * (k-1)! * sigma_2(k). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, s n k * ((k - 1).factorial : ℤ) * (ArithmeticFunction.sigma 2 k : ℤ)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n.factorial : ℝ) * (-1) ^ n * (riemannZeta 3).re * n * Real.exp n
        / (8 * (Real.exp 1 - 1) ^ (n + 2))) := by
  sorry

end OMA.S_oeis_a330450
