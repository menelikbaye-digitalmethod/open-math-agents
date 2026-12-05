import OMAReductions.R_oeis_a338263_R1
import Mathlib
/-!
# A338263, step `oeis-a338263.R1.H2`: split at `m = 2000`
* `H1`: `m ≤ 2000` (proved with explicit witnesses, primality by `norm_num`);
* `H2`: `m > 2000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a338263_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ m : ℕ, m % 8 = 7 → m ≤ 2000 →
    ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

/-- The remaining range. -/
def H2 : Prop := ∀ m : ℕ, m % 8 = 7 → 2000 < m →
    ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

theorem main : H1 → H2 → OMA.R_oeis_a338263_R1.H2 := by
  intro h1 h2 m c0
  by_cases h : m ≤ 2000
  · exact h1 m c0 h
  · exact h2 m c0 (by omega)

end OMA.R_oeis_a338263_R1_H2_R1
