import OMAReductions.R_oeis_a392116_R1
import Mathlib
/-!
# A392116, step `oeis-a392116.R1.H1` (prime gaps `10k`): split at `k = 18`
* `H1`: `k ≤ 18` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `k > 18` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a392116_R1_H1_R1

/-- The finite range. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → k ≤ 18 →
    ∃ p : ℕ, p.Prime ∧ (p+10*k).Prime ∧
    ∀ q : ℕ, p < q → q < p+10*k → ¬ q.Prime

/-- The remaining range. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → 18 < k →
    ∃ p : ℕ, p.Prime ∧ (p+10*k).Prime ∧
    ∀ q : ℕ, p < q → q < p+10*k → ¬ q.Prime

theorem main : H1 → H2 → OMA.R_oeis_a392116_R1.H1 := by
  intro h1 h2 k c0
  by_cases h : k ≤ 18
  · exact h1 k c0 h
  · exact h2 k c0 (by omega)

end OMA.R_oeis_a392116_R1_H1_R1
