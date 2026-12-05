import Mathlib

/-!
# OEIS A330388: asymptotic conjecture

Source: https://oeis.org/A330388

Credit: @max-otc

Claim: a(n) ~ n! * (-1)^(n+1) * Pi^2 * exp(n) / (24 * (exp(1) - 1)^(n+1)) as n → ∞ (Kotesovec's conjecture).
Conventions: offset 1. The sequence is defined by the OEIS formula a(n) = Sum_{k=1..n} Stirling1(n,k) * (k-1)! * A000593(k), with signed Stirling numbers of the first kind given by the recurrence s(n+1,k+1) = s(n,k) - n*s(n,k+1). A000593(k) is the sum of the odd divisors of k. The e.g.f. definition itself is not used directly.
-/

namespace OMA.S_oeis_a330388

/-- A000593: sum of odd divisors of k. -/
def oddDivSum (k : ℕ) : ℤ := ∑ d ∈ (Nat.divisors k).filter Odd, (d : ℤ)

/-- Signed Stirling numbers of the first kind via the standard recurrence. -/
def stirling1 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stirling1 n k - (n : ℤ) * stirling1 n (k + 1)

/-- A330388 via a(n) = Sum_{k=1..n} Stirling1(n,k) * (k-1)! * A000593(k). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, stirling1 n k * ((Nat.factorial (k - 1) : ℕ) : ℤ) * oddDivSum k

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => (Nat.factorial n : ℝ) * (-1) ^ (n + 1) * Real.pi ^ 2 * Real.exp n
      / (24 * (Real.exp 1 - 1) ^ (n + 1))) := by
  sorry

end OMA.S_oeis_a330388
