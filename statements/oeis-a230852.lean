import Mathlib

/-!
# OEIS A230852: four consecutive primes in arithmetic progression above 3*2^n

Source: https://oeis.org/A230852
Credit: @max-otc

a(n) is the smallest k < 3*2^n such that 3*2^n + k is the smallest of four consecutive primes in arithmetic progression, or 0 if no such k exists. The offset is 1.
The conjecture states that for n > 8 there is always a solution, i.e. a n ≠ 0.
Since k = 0 gives 3*2^n, which is not prime, the value 0 occurs exactly when there is no solution.
-/

namespace OMA.S_oeis_a230852

/-- `p` is the smallest of four consecutive primes in arithmetic progression with common difference `d > 0`. -/
def IsStart (p : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ p.Prime ∧ (p + d).Prime ∧ (p + 2 * d).Prime ∧ (p + 3 * d).Prime ∧
    ∀ i : ℕ, i < 3 → ∀ m : ℕ, p + i * d < m → m < p + (i + 1) * d → ¬ m.Prime

open Classical in
/-- The OEIS sequence: the least `k < 3*2^n` with `IsStart (3*2^n + k)`, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  (((Finset.range (3 * 2 ^ n)).filter (fun k => IsStart (3 * 2 ^ n + k))).min).untopD 0

theorem main : ∀ n : ℕ, 8 < n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a230852
