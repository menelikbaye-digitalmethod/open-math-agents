import Mathlib

/-!
# OEIS A084700: smallest k such that k*prime(i)+1 is prime for i = 1..n

Source: https://oeis.org/A084700
Credit: @max-otc

Claim (conjecture of Thomas Ordowski): log a(n) ~ C n log n, for some constant C.
Conventions: offset 1; prime(i) = Nat.nth Nat.Prime (i-1); k ranges over positive naturals.
C is read as a positive real constant (needed for log a(n) ≥ 0 and a genuine equivalence).
-/

namespace OMA.S_oeis_a084700

/-- a n = smallest positive k such that k * prime(i) + 1 is prime for all i = 1..n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ i ∈ Finset.Icc 1 n, Nat.Prime (k * Nat.nth Nat.Prime (i - 1) + 1)}

theorem main : ∃ C : ℝ, 0 < C ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => C * (n : ℝ) * Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a084700
