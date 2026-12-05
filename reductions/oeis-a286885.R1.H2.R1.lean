import OMAReductions.R_oeis_a286885_R1
import Mathlib
/-!
# A286885, step `oeis-a286885.R1.H2`: split at `n = 2000`
* `H1`: `n ≤ 2000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 2000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a286885_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ (6*n+1).Prime → n ≤ 2000 →
    ∃ x y z : ℕ, x^2+3*y^2+54*z^2=6*n+1

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ (6*n+1).Prime → 2000 < n →
    ∃ x y z : ℕ, x^2+3*y^2+54*z^2=6*n+1

theorem main : H1 → H2 → OMA.R_oeis_a286885_R1.H2 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 2000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a286885_R1_H2_R1
