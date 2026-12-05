import Mathlib

/-!
# OEIS A285933: twin primes (6k-3)*2^n ± 1

Source: https://oeis.org/A285933
Credit: @max-otc

Claim: a(n), the smallest k ≥ 1 such that (6k-3)*2^n-1 and (6k-3)*2^n+1 are both prime, satisfies a(n) ~ (n*log 2)^2/9 as n → ∞.
Conventions: offset 1; k ranges over positive naturals. a is defined with sInf, so it would be 0 if no such k existed (the conjecture implicitly requires existence for large n).
The equivalence is stated as Asymptotics.IsEquivalent at atTop over ℝ.
-/

namespace OMA.S_oeis_a285933

/-- a n is the least k ≥ 1 with (6k-3)*2^n-1 and (6k-3)*2^n+1 both prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Nat.Prime ((6 * k - 3) * 2 ^ n - 1) ∧ Nat.Prime ((6 * k - 3) * 2 ^ n + 1)}

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => ((n : ℝ) * Real.log 2) ^ 2 / 9) := by
  sorry

end OMA.S_oeis_a285933
