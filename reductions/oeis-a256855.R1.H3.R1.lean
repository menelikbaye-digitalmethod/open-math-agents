import OMAReductions.R_oeis_a256855_R1
import Mathlib
/-!
# A256855, step `oeis-a256855.R1.H3`: split at `n = 2000`
* `H1`: `n ≤ 2000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 2000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a256855_R1_H3_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 2000 →
    ∃ x y : ℕ, ∃ z : ℤ,
  (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, 2000 < n →
    ∃ x y : ℕ, ∃ z : ℤ,
  (n : ℤ) = (x : ℤ) * (3 * x + 1) / 2 + 3 * (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a256855_R1.H3 := by
  intro h1 h2 n 
  by_cases h : n ≤ 2000
  · exact h1 n  h
  · exact h2 n  (by omega)

end OMA.R_oeis_a256855_R1_H3_R1
