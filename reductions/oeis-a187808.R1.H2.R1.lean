import OMAReductions.R_oeis_a187808_R1
import Mathlib
/-!
# A187808, step `oeis-a187808.R1.H2` (even `n`): split at `n = 400`
* `H1`: `n ≤ 400` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 400` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a187808_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 5 < n → n % 2 = 0 → n ≤ 400 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧
      (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧
      (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → n % 2 = 0 → 400 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧
      (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧
      (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a187808_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 400
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a187808_R1_H2_R1
