import Mathlib

/-!
# OEIS A224888: a(n) ~ A093343(n)

Source: https://oeis.org/A224888
Credit: @max-otc

Claim: the n-th prime of the form p^2 + (q-p)^2 (p, q consecutive primes) is asymptotically
equivalent to the n-th prime of the form (p^2+q^2)/2 (A093343), as n tends to infinity.
Conventions: both sequences have offset 1, so a n = nth (n-1). Equivalence is IsEquivalent
atTop over ℝ.
-/

namespace OMA.S_oeis_a224888

/-- A224888 (offset 1): primes of the form p^2 + (q-p)^2, p and q consecutive primes. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun m => m.Prime ∧ ∃ k, (Nat.nth Nat.Prime k) ^ 2
    + (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 = m) (n - 1)

/-- A093343 (offset 1): primes of the form (p^2+q^2)/2, p and q consecutive primes. -/
noncomputable def b (n : ℕ) : ℕ :=
  Nat.nth (fun m => m.Prime ∧ ∃ k, (Nat.nth Nat.Prime k) ^ 2
    + (Nat.nth Nat.Prime (k + 1)) ^ 2 = 2 * m) (n - 1)

theorem main : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (b n : ℝ)) := by
  sorry

end OMA.S_oeis_a224888
