import Mathlib

/-!
# OEIS A375472: least k such that 2^k has exactly 2n ternary 1's

Source: https://oeis.org/A375472

Credit: @max-otc

Claim: a(n) ~ 6*log_2(3)*n as n → ∞, where a(n) is the least k such that the ternary representation of 2^k has exactly 2*n digits equal to 1, or -1 if no such k exists.
Conventions: offset 0, a : ℕ → ℤ, the digit count uses Nat.digits 3 (2^k), and the asymptotic claim is stated with Asymptotics.IsEquivalent over the reals along Filter.atTop.
-/

namespace OMA.S_oeis_a375472

open Classical in
/-- A375472: least k such that 2^k has exactly 2*n ternary digits equal to 1, or -1 if no such k exists. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, ((Nat.digits 3 (2 ^ k)).count 1) = 2 * n then (Nat.find h : ℤ) else -1

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 6 * Real.logb 2 3 * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a375472
