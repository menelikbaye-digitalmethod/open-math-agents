import OMAReductions.R_oeis_a057368_R1
import Mathlib
/-!
# A057368, step `oeis-a057368.R1.H3` (primes `n ≡ 1 mod 4`): split at `n = 5000`
* `H1`: `n ≤ 5000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 5000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a057368_R1_H3_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n.Prime → n % 4 = 1 → n ≤ 5000 →
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, n.Prime → n % 4 = 1 → 5000 < n →
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a057368_R1.H3 := by
  intro h1 h2 n c0 c1
  by_cases h : n ≤ 5000
  · exact h1 n c0 c1 h
  · exact h2 n c0 c1 (by omega)

end OMA.R_oeis_a057368_R1_H3_R1
