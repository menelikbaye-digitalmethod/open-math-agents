import Mathlib

/-!
# A270751: the (r,1)-greedy sequence for r(k) = 1/(k*phi)

Source: https://oeis.org/A270751 and https://oeis.org/A270584
Credit: @marcusbuffett

A270751 (offset 1): with phi the golden ratio and r(k) = 1/(k*phi), a(1) is the least
positive integer m with r(1)/m < 1, and a(n) is the least positive integer m with
r(1)/a(1) + ... + r(n-1)/a(n-1) + r(n)/m < 1.

A270584 (offset 1): denominators of the r-Egyptian fraction expansion of phi - 1 with
r(k) = 1/(k+1): f(0) = phi - 1, n(k) = ceiling(r(k)/f(k-1)) and f(k) = f(k-1) - r(k)/n(k).
The entry's comment writes floor here, but its terms (1, 3, 37, 1204, ...) and its
Mathematica program use Ceiling, so we use the ceiling.

Conjecture (R. J. Mathar): a(n) = A270584(n-1) for n > 1.
-/

namespace OMA.S_oeis_a270751

/-- r(k) = 1/(k*phi). -/
noncomputable def r (k : ℕ) : ℝ := 1 / (k * Real.goldenRatio)

/-- The greedy choice at step n after partial sum s: the least positive m with s + r(n)/m < 1. -/
noncomputable def choice (s : ℝ) (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ s + r n / m < 1}

/-- S n = r(1)/a(1) + ... + r(n)/a(n). -/
noncomputable def S : ℕ → ℝ
  | 0 => 0
  | n + 1 => S n + r (n + 1) / (choice (S n) (n + 1) : ℝ)

/-- A270751(n) for n >= 1. -/
noncomputable def a (n : ℕ) : ℕ := choice (S (n - 1)) n

/-- The remainders f(k) of the r-Egyptian expansion of phi - 1, r(k) = 1/(k+1). -/
noncomputable def f : ℕ → ℝ
  | 0 => Real.goldenRatio - 1
  | k + 1 => f k - (1 / ((k + 1 : ℕ) + 1 : ℝ)) / (⌈(1 / ((k + 1 : ℕ) + 1 : ℝ)) / f k⌉ : ℝ)

/-- A270584(k) for k >= 1. -/
noncomputable def b (k : ℕ) : ℤ := ⌈(1 / ((k : ℝ) + 1)) / f (k - 1)⌉

theorem main : ∀ n : ℕ, 1 < n → (a n : ℤ) = b (n - 1) := by
  sorry

end OMA.S_oeis_a270751
