import OMAReductions.R_oeis_a234429_R1
import Mathlib
/-!
# A234429, step `oeis-a234429.R1.H1`: split at `m = 109`
* `H1`: `m ≤ 109` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `m > 109` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a234429_R1_H1_R1
open OMA.S_oeis_a234429
/-- The finite range. -/
def H1 : Prop := ∀ m : ℕ, 10 ≤ m → m % 9 = 1 → m ≤ 109 →
    ∃ p : ℕ, p.Prime ∧ digitSum (p ^ 2) = m

/-- The remaining range. -/
def H2 : Prop := ∀ m : ℕ, 10 ≤ m → m % 9 = 1 → 109 < m →
    ∃ p : ℕ, p.Prime ∧ digitSum (p ^ 2) = m

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1.H1 := by
  intro h1 h2 m c0 c1
  by_cases h : m ≤ 109
  · exact h1 m c0 c1 h
  · exact h2 m c0 c1 (by omega)

end OMA.R_oeis_a234429_R1_H1_R1
