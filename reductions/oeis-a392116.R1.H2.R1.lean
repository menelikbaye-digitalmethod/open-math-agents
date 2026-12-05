import OMAReductions.R_oeis_a392116_R1
import Mathlib
/-!
# A392116, step `oeis-a392116.R1.H2` (prime gaps `10k+4`): split at `k = 17`
* `H1`: `k ≤ 17` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `k > 17` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a392116_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → k ≤ 17 →
    ∃ p : ℕ, 5 < p ∧ p.Prime ∧ (p+10*k+4).Prime ∧
    ∀ q : ℕ, p < q → q < p+10*k+4 → ¬ q.Prime

/-- The remaining range. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → 17 < k →
    ∃ p : ℕ, 5 < p ∧ p.Prime ∧ (p+10*k+4).Prime ∧
    ∀ q : ℕ, p < q → q < p+10*k+4 → ¬ q.Prime

theorem main : H1 → H2 → OMA.R_oeis_a392116_R1.H2 := by
  intro h1 h2 k c0
  by_cases h : k ≤ 17
  · exact h1 k c0 h
  · exact h2 k c0 (by omega)

end OMA.R_oeis_a392116_R1_H2_R1
