import Mathlib

/-!
# OEIS A381238: floor of the iterated sec^2 sequence

Source: https://oeis.org/A381238

Credit: @max-otc

Claim: every nonnegative integer appears in the sequence a(n) = floor(b(n)), where b(0) = 1 and b(n) = sec^2(b(n-1)).
Conventions: offset 0; b is a real sequence with sec^2 x = 1 / (cos x)^2 (Lean's 1/0 = 0 convention is irrelevant for the actual orbit); a n is the integer floor of b n.
Not stated here: the companion sequence A382148 (indices of first occurrence).
-/

namespace OMA.S_oeis_a381238

/-- The real sequence b(0) = 1, b(n+1) = sec^2(b(n)) = 1 / cos(b(n))^2. -/
noncomputable def b : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 / (Real.cos (b n)) ^ 2

/-- The sequence a(n) = floor(b(n)). -/
noncomputable def a (n : ℕ) : ℤ := ⌊b n⌋

theorem main : ∀ k : ℕ, ∃ n : ℕ, a n = (k : ℤ) := by
  sorry

end OMA.S_oeis_a381238
