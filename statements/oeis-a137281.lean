import Mathlib

/-!
# OEIS A137281: asymptotic conjecture for numbers k with T(k) not divisible by T(i), 1 < i < k

Source: https://oeis.org/A137281

Credit: @max-otc

Claim: there is a real constant C with a(n) ~ C * n * log n as n tends to infinity (Harry Richman's conjecture).
Conventions: offset 1; a(n) is the n-th (1-indexed) k ≥ 2 with T(k) not divisible by T(i) for all 1 < i < k. T(k) = k(k+1)/2.
k = 1 is excluded, matching the data (the sequence starts 2, 4, 7, ...); k = 2 is included (vacuous condition).
Not stated here: nothing; C is existentially quantified, with no further constraint.
-/

namespace OMA.S_oeis_a137281

/-- The k-th triangular number. -/
def T (k : ℕ) : ℕ := k * (k + 1) / 2

/-- Membership predicate: k ≥ 2 and T(i) does not divide T(k) for all 1 < i < k. -/
def P (k : ℕ) : Prop := 2 ≤ k ∧ ∀ i : ℕ, 1 < i → i < k → ¬ (T i ∣ T k)

/-- A137281 with offset 1: the n-th term (n ≥ 1) is the (n-1)-th element (0-indexed) of P. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main : ∃ C : ℝ, Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => C * (n : ℝ) * Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a137281
