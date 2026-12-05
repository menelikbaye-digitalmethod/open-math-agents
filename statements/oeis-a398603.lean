import Mathlib

/-!
# OEIS A398603 versus A093365

Source: https://oeis.org/A398603

Credit: @max-otc

Conjecture: a(n) = A093365(n) for all n ≥ 13, where a is A398603 (sums of two squares, zeros allowed)
and A093365 is the same with two nonzero squares.
Convention: both sequences have offset 1. The progression has n terms, a common difference d ≥ 1, and
ends at m, so every term is nonnegative. The least such m is taken for each n.
-/

namespace OMA.S_oeis_a398603

/-- Sum of two squares, zero allowed (A001481). -/
def P1 (k : ℕ) : Prop := ∃ x y : ℕ, x ^ 2 + y ^ 2 = k

/-- Sum of two nonzero squares. -/
def P2 (k : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = k

/-- Least end m of an n-term arithmetic progression with difference d ≥ 1 whose terms all satisfy P. -/
noncomputable def leastEnd (P : ℕ → Prop) (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ d : ℕ, 0 < d ∧ d * (n - 1) ≤ m ∧ ∀ i < n, P (m - d * i)}

/-- A398603. -/
noncomputable def A398603 (n : ℕ) : ℕ := leastEnd P1 n

/-- A093365. -/
noncomputable def A093365 (n : ℕ) : ℕ := leastEnd P2 n

theorem main : ∀ n : ℕ, 13 ≤ n → A398603 n = A093365 n := by
  sorry

end OMA.S_oeis_a398603
