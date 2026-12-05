import Mathlib

/-!
# OEIS A270270: number of n-digit numbers in A270048

Source: https://oeis.org/A270270
Credit: @max-otc

Claim: lim_{n -> infinity} a(n)/a(n-1) = sqrt(10), where a(n) counts the terms of A270048 with exactly n digits.
Conventions: A270048 is b with b 0 = 0 (its a(1)) and b (k+1) = b k + (k+1) * (number of digits of b k), where 0 has 1 digit.
The sequence b is strictly increasing, so counting indices counts distinct terms. Since b k ≥ k, the n-digit terms have index k < 10^n.
a is defined for n ≥ 1 (offset 1); the limit is taken as n tends to infinity, so a 0 plays no role.
-/

namespace OMA.S_oeis_a270270

/-- A270048, 0-indexed: `b 0 = 0`, `b (k+1) = b k + (k+1) * (digits of b k)`, with 0 having one digit. -/
def b : ℕ → ℕ
  | 0 => 0
  | k + 1 => b k + (k + 1) * (Nat.log 10 (b k) + 1)

/-- A270270: the number of n-digit terms of A270048. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun k => Nat.log 10 (b k) + 1 = n)).card

theorem main : Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
    (nhds (Real.sqrt 10)) := by
  sorry

end OMA.S_oeis_a270270
