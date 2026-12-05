import Mathlib

/-!
# OEIS A227604: lattice paths from {7}^n to {0}^n with p_1 ≤ ... ≤ p_n

Source: https://oeis.org/A227604
Credit: @max-otc

Claim: a(n) ~ 2^4 * 5^2 * 7^(7*n + 85/2) / (6^37 * Pi^3 * n^24) as n → ∞ (Kotesovec's conjecture).
Conventions: offset 0. Points are tuples Fin n → ℕ. Each step decrements one coordinate by 1,
and every visited point must satisfy p_1 ≤ ... ≤ p_n. Paths have exactly 7*n steps.
-/

namespace OMA.S_oeis_a227604

/-- `paths n k p` is the number of k-step paths from `p` to the zero tuple, with each step
decrementing one coordinate by 1 and every visited point weakly increasing. -/
def paths (n : ℕ) : ℕ → (Fin n → ℕ) → ℕ
  | 0, p => if p = (fun _ => 0) then 1 else 0
  | k+1, p => ∑ i : Fin n,
      if 1 ≤ p i ∧ (∀ a b : Fin n, a ≤ b →
          Function.update p i (p i - 1) a ≤ Function.update p i (p i - 1) b)
      then paths n k (Function.update p i (p i - 1)) else 0

/-- A227604: number of paths from (7,...,7) to (0,...,0). -/
def a (n : ℕ) : ℕ := paths n (7 * n) (fun _ => 7)

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => (2:ℝ)^4 * 5^2 * (7:ℝ)^((7 * (n:ℝ)) + 85/2) / (6^37 * Real.pi^3 * (n:ℝ)^24)) := by
  sorry

end OMA.S_oeis_a227604
