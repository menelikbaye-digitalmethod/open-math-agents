import Mathlib

/-!
# OEIS A330354: Kotesovec's asymptotic conjecture

Source: https://oeis.org/A330354

Credit: @max-otc

Claim: a(n) ~ n! * (-1)^n * Pi^2 * exp(n) / (24 * (exp(1) - 1)^(n+1)) as n → ∞.
Conventions: offset 1. a(n) is defined by the OEIS formula
a(n) = Sum_{k=1..n} Stirling1(n,k) * (k-1)! * sigma(k), with signed Stirling numbers of the first kind
(defined by recursion below). This formula is equivalent to the e.g.f. in the title.
Not stated here: nothing.
-/

namespace OMA.S_oeis_a330354

/-- Signed Stirling numbers of the first kind. -/
def stirling1 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stirling1 n k - (n : ℤ) * stirling1 n (k + 1)

/-- A330354 via a(n) = Sum_{k=1..n} Stirling1(n,k) * (k-1)! * sigma(k). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n,
    stirling1 n k * ((Nat.factorial (k - 1) * ArithmeticFunction.sigma 1 k : ℕ) : ℤ)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (Nat.factorial n : ℝ) * (-1) ^ n * Real.pi ^ 2 * Real.exp n
        / (24 * (Real.exp 1 - 1) ^ (n + 1))) := by
  sorry

end OMA.S_oeis_a330354
