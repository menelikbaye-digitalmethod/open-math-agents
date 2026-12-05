import OMAReductions.R_oeis_a003327_R1
import Mathlib
/-!
# A003327, step `oeis-a003327.R1.H2` (odd `n`): split at `n = 7373170280034`
* `H1`: `n ≤ 7373170280034` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 7373170280034` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a003327_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 7373170279914 < n → n % 2 = 1 → (∀ q d : ℕ, 1 < d → n = q*d^3 → q ≤ 7373170279850) → n ≤ 7373170280034 →
    ∃ m k u v : ℕ, u < m ∧ v < k ∧
      n = 2*m^3 + k^3 + (k+1)^3 + 6*m*u^2 + 3*(2*k+1)*v*(v+1)

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 7373170279914 < n → n % 2 = 1 → (∀ q d : ℕ, 1 < d → n = q*d^3 → q ≤ 7373170279850) → 7373170280034 < n →
    ∃ m k u v : ℕ, u < m ∧ v < k ∧
      n = 2*m^3 + k^3 + (k+1)^3 + 6*m*u^2 + 3*(2*k+1)*v*(v+1)

theorem main : H1 → H2 → OMA.R_oeis_a003327_R1.H2 := by
  intro h1 h2 n c0 c1 c2
  by_cases h : n ≤ 7373170280034
  · exact h1 n c0 c1 c2 h
  · exact h2 n c0 c1 c2 (by omega)

end OMA.R_oeis_a003327_R1_H2_R1
