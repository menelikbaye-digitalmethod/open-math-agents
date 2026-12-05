import OMAReductions.R_oeis_a377224_R1
import Mathlib
/-!
# A377224, step `oeis-a377224.R1.H2`: split at `n = 3000`
* `H1`: `n ≤ 3000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 3000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a377224_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≠ 1 → n % 3 = 1 → n ≤ 3000 →
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, n ≠ 1 → n % 3 = 1 → 3000 < n →
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2

theorem main : H1 → H2 → OMA.R_oeis_a377224_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 3000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a377224_R1_H2_R1
