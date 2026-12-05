import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Nth
import Mathlib.Algebra.Order.Floor.Ring

/-!
# OEIS A086844 and the parity of iterated floors

Source: https://oeis.org/A086844
Credit: @NoahThatsWack

In August 2003 Benoit Cloitre conjectured that for every positive integer
`z`, the positive odd seeds whose entire orbit under `m ↦ ⌊r(z)m⌋`
is odd, listed in increasing order as `a(1), a(2), …`, have ultimately
periodic differences `a(n) - 4n`. Here `r(z) = (z + √(z² + 4z))/2`.
The displayed sequence A086844 is the case `z = 2`.
-/

namespace OMA.S_oeis_a086844

noncomputable def r (z : ℕ) : ℝ :=
  ((z : ℝ) + Real.sqrt ((z : ℝ) ^ 2 + 4 * z)) / 2

noncomputable def step (z : ℕ) (m : ℤ) : ℤ := ⌊r z * m⌋

def good (z m : ℕ) : Prop := 0 < m ∧ ∀ k : ℕ, Odd ((step z)^[k] (m : ℤ))

noncomputable def a (z n : ℕ) : ℕ := Nat.nth (good z) (n - 1)

theorem main : ∀ z : ℕ, 1 ≤ z → ∃ p N : ℕ, 0 < p ∧ 1 ≤ N ∧
    ∀ n ≥ N, (a z (n+p) : ℤ) - 4 * (n+p : ℕ) = (a z n : ℤ) - 4 * n := by
  sorry

end OMA.S_oeis_a086844
