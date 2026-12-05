import OMAReductions.R_oeis_a196660_R1
import Mathlib
/-!
# A196660, step `oeis-a196660.R1.H2`: split at `n = 3000`
* `H1`: `n ≤ 3000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 3000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a196660_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → 1001 < n → n ≤ 3000 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n + (n - 1))

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → 1001 < n → 3000 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n + (n - 1))

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 3000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a196660_R1_H2_R1
