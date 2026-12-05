import OMAReductions.R_oeis_a352627_R1
import Mathlib
/-!
# A352627, step `oeis-a352627.R1.H1` (`n ≡ 1 mod 4`): split at `n = 2000`
* `H1`: `n ≤ 2000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `n > 2000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a352627_R1_H1_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n % 4 = 1 → n ≤ 2000 →
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n

/-- The remaining range. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 1 → 2000 < n →
    ∃ a b c d : ℕ, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n

theorem main : H1 → H2 → OMA.R_oeis_a352627_R1.H1 := by
  intro h1 h2 n c0
  by_cases h : n ≤ 2000
  · exact h1 n c0 h
  · exact h2 n c0 (by omega)

end OMA.R_oeis_a352627_R1_H1_R1
