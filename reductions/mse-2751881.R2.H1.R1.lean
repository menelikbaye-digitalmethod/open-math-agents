import OMAReductions.R_mse_2751881_R2
import Mathlib
/-!
# MSE 2751881, step `mse-2751881.R2.H1`: split at `n = 10002700`
* `H1`: `n ≤ 10002700` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 10002700` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_mse_2751881_R2_H1_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, 10000000 < n → n % 9 = 4 → (¬ ∃ a b k : ℕ, n = (3*a+1)^3+(3*b+1)^3+54*(k+1)^2+2) → n ≤ 10002700 →
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(n:ℤ) = s^3+t^3+27*(s*u^2+t*v^2)

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 10000000 < n → n % 9 = 4 → (¬ ∃ a b k : ℕ, n = (3*a+1)^3+(3*b+1)^3+54*(k+1)^2+2) → 10002700 < n →
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(n:ℤ) = s^3+t^3+27*(s*u^2+t*v^2)

theorem main : H1 → H2 → OMA.R_mse_2751881_R2.H1 := by
  intro h1 h2 n c0 c1 c2
  by_cases h : n ≤ 10002700
  · exact h1 n c0 c1 c2 h
  · exact h2 n c0 c1 c2 (by omega)

end OMA.R_mse_2751881_R2_H1_R1
