import Mathlib

/-!
# A270916: the (r,1)-greedy sequence for r(k) = 1/(k*sqrt(2))

Source: https://oeis.org/A270916 and https://oeis.org/A270582
Credit: @marcusbuffett

A270916 (offset 1): with r(k) = 1/(k*sqrt(2)), a(1) is the least positive integer m with
r(1)/m < 1, and a(n) is the least positive integer m with
r(1)/a(1) + ... + r(n-1)/a(n-1) + r(n)/m < 1.

A270582 (offset 1): denominators of the r-Egyptian fraction expansion of sqrt(2) - 1 with
r(k) = 1/(k+1): f(0) = sqrt(2) - 1, n(k) = ceiling(r(k)/f(k-1)) and f(k) = f(k-1) - r(k)/n(k).
The entry's comment writes floor here, but its terms (2, 3, 5, 65, ...) and its Mathematica
program use Ceiling, so we use the ceiling.

Conjecture (R. J. Mathar): a(n) = A270582(n-1). Since A270582 starts at index 1, this is
read for n >= 2.
-/

namespace OMA.S_oeis_a270916

/-- r(k) = 1/(k*sqrt(2)). -/
noncomputable def r (k : ℕ) : ℝ := 1 / (k * Real.sqrt 2)

/-- The greedy choice at step n after partial sum s: the least positive m with s + r(n)/m < 1. -/
noncomputable def choice (s : ℝ) (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ s + r n / m < 1}

/-- S n = r(1)/a(1) + ... + r(n)/a(n). -/
noncomputable def S : ℕ → ℝ
  | 0 => 0
  | n + 1 => S n + r (n + 1) / (choice (S n) (n + 1) : ℝ)

/-- A270916(n) for n >= 1. -/
noncomputable def a (n : ℕ) : ℕ := choice (S (n - 1)) n

/-- The remainders f(k) of the r-Egyptian expansion of sqrt(2) - 1, r(k) = 1/(k+1). -/
noncomputable def f : ℕ → ℝ
  | 0 => Real.sqrt 2 - 1
  | k + 1 => f k - (1 / ((k + 1 : ℕ) + 1 : ℝ)) / (⌈(1 / ((k + 1 : ℕ) + 1 : ℝ)) / f k⌉ : ℝ)

/-- A270582(k) for k >= 1. -/
noncomputable def b (k : ℕ) : ℤ := ⌈(1 / ((k : ℝ) + 1)) / f (k - 1)⌉

theorem main : ∀ n : ℕ, 2 ≤ n → (a n : ℤ) = b (n - 1) := by
  sorry

end OMA.S_oeis_a270916
